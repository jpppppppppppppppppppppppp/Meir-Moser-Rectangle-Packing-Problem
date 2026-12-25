import ProofFormalization.RuntimeBinFreeze
import ProofFormalization.SourceFreezeAE
import ProofFormalization.ConstructionRuntimeMeasurability
import ProofFormalization.RuntimeQuotaMarks

/-! Measurable finite-pool sections for the actual single-bin overflow event. -/
namespace TailPacking.RuntimeBinProbability

open Set MeasureTheory ProbabilityTheory PackingState Scheduling ConstructionRuntime
  ConstructionRuntimeMeasurability ProtocolMeasurability PhysicalMeasurability

noncomputable section
set_option maxHeartbeats 800000
attribute [local irreducible] Bins.binStart Bins.binLength

abbrev decision (origin horizon : ℕ) : QueryMachine.Decision :=
  QueryMachine.stateDecision (initial origin) command (step origin horizon)

def historyState (origin horizon time : ℕ) : AdaptiveQueries.History time → ConstructionRuntime.State :=
  QueryMachine.foldState (initial origin) command (step origin horizon) time

theorem historyState_actual (origin horizon time : ℕ) (sample : AdaptiveQueries.Sample) :
    historyState origin horizon time (AdaptiveQueries.history (QueryMachine.policy (decision origin horizon)) time sample) =
      run origin horizon time sample := rfl

theorem measurable_historyState (origin horizon time : ℕ) : Measurable (historyState origin horizon time) :=
  QueryMachine.measurable_foldState (initial origin) command (step origin horizon)
    measurable_command (measurable_step origin horizon) time

def historyCursor (origin horizon time : ℕ) (history : AdaptiveQueries.History time) : ℕ :=
  (historyState origin horizon time history).physical.cursor

theorem measurable_historyCursor (origin horizon time : ℕ) : Measurable (historyCursor origin horizon time) :=
  measurable_physical_cursor.comp (measurable_runtime_physical.comp (measurable_historyState origin horizon time))

def poolKey (pool : Finset PieceId) (index : Fin pool.card) : PieceId :=
  (pool.equivFin.symm index).val

theorem poolKey_mem (pool : Finset PieceId) (index : Fin pool.card) : poolKey pool index ∈ pool :=
  (pool.equivFin.symm index).property

theorem poolKey_injective (pool : Finset PieceId) : Function.Injective (poolKey pool) := by
  intro left right h
  exact pool.equivFin.symm.injective (Subtype.ext h)

def keys (pool : Finset PieceId) : Fin pool.card ⊕ Fin 0 → ℕ :=
  Sum.elim (fun index => RuntimeKeys.quota (poolKey pool index)) Fin.elim0

theorem keys_injective (pool : Finset PieceId) : Function.Injective (keys pool) := by
  intro left right h
  cases left with
  | inl left =>
    cases right with
    | inl right => exact congrArg Sum.inl (poolKey_injective pool (RuntimeKeys.quota_injective h))
    | inr right => exact Fin.elim0 right
  | inr left => exact Fin.elim0 left

def quotaTotal (pool : Finset PieceId) (registry : Registry) (origin bin : ℕ)
    (marks : Fin pool.card → ℝ) : ℝ :=
  ∑ index, (ActualJobAllocation.jobQuota origin (registry.records (poolKey pool index)) (unitMark (marks index)) bin : ℝ)

attribute [local irreducible] ActualJobAllocation.jobQuota

theorem measurable_quotaTotal (pool : Finset PieceId) (origin bin : ℕ) : Measurable
    (fun input : Registry × (Fin pool.card → ℝ) => quotaTotal pool input.1 origin bin input.2) := by
  unfold quotaTotal
  apply Finset.measurable_sum
  intro index _
  have hr : Measurable (fun input : Registry × (Fin pool.card → ℝ) => input.1.records (poolKey pool index)) :=
    (measurable_pi_apply (poolKey pool index)).comp (measurable_registry_records.comp measurable_fst)
  have hm : Measurable (fun input : Registry × (Fin pool.card → ℝ) => unitMark (input.2 index)) :=
    measurable_unitMark.comp ((measurable_pi_apply index).comp measurable_snd)
  have hn : Measurable (fun input : Registry × (Fin pool.card → ℝ) =>
      ActualJobAllocation.jobQuota origin (input.1.records (poolKey pool index)) (unitMark (input.2 index)) bin) :=
    (AllocationMeasurability.measurable_jobQuota origin bin).comp (hr.prodMk hm)
  exact (Measurable.of_discrete : Measurable (fun n : ℕ => (n : ℝ))).comp hn

theorem quotaTotal_actual_pool (registry : Registry) (origin bin : ℕ)
    (marks : Fin (BinRevelation.pool registry origin bin).card → ℝ) :
    quotaTotal (BinRevelation.pool registry origin bin) registry origin bin marks =
      poolQuotaTotal registry origin bin (fun index => unitMark (marks index)) := rfl

theorem uniformMarks_unitMark_ae (count : ℕ) :
    ∀ᵐ marks ∂Concentration.uniformMarks count, ∀ index, unitMark (marks index) = marks index := by
  rw [ae_all_iff]
  intro index
  have hp := measurePreserving_eval (fun _ : Fin count => AdaptiveQueries.uniformLaw) index
  have hu : ∀ᵐ mark ∂AdaptiveQueries.uniformLaw, mark ∈ Ico (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ico
  exact (hp.quasiMeasurePreserving.ae hu).mono (fun marks hm => unitMark_eq_of_mem hm)

attribute [local irreducible] quotaTotal

def emptySizes : Fin 0 → ℕ := Fin.elim0

local instance binFreezePermutationMeasurableSpace (size : ℕ) : MeasurableSpace (Equiv.Perm (Fin size)) := ⊤

/-- The law for the auxiliary empty permutation factor integrates out exactly. -/
theorem sourceLaw_quota_section (pool : Finset PieceId) (registry : Registry) (origin bin : ℕ)
    (bound : ℝ) :
    PoolSampling.sourceLaw (Fin pool.card) emptySizes
      {marks | bound ≤ quotaTotal pool registry origin bin marks.1} =
      Concentration.uniformMarks pool.card {marks | bound ≤ quotaTotal pool registry origin bin marks} := by
  have hset : MeasurableSet {marks | bound ≤ quotaTotal pool registry origin bin marks} :=
    measurableSet_le measurable_const ((measurable_quotaTotal pool origin bin).comp
      (measurable_const.prodMk measurable_id))
  change ((Concentration.uniformMarks pool.card).prod
    (PermutationConcentration.binPermutationLaw emptySizes))
      (Prod.fst ⁻¹' {marks | bound ≤ quotaTotal pool registry origin bin marks}) = _
  rw [← Measure.map_apply measurable_fst hset, Measure.map_fst_prod, measure_univ, one_smul]

/-- The conditional event checks the genuine input first and then its actual
shared-mark quota sum. The theorem is applicable to real frozen histories. -/
theorem eventually_actual_quota_section :
    ∃ origin₀ : ℕ, 1 ≤ origin₀ ∧ ∀ origin, origin₀ ≤ origin → ∀ horizon time sample bin,
      PoolSampling.sourceLaw (Fin (BinRevelation.pool (run origin horizon time sample).physical.registry origin bin).card)
        emptySizes {marks |
          inputFailure (run origin horizon time sample).physical.registry origin bin = none ∧
          (9 / 10 : ℝ) * Bins.binLength (Bins.binStart origin bin) ≤
            quotaTotal (BinRevelation.pool (run origin horizon time sample).physical.registry origin bin)
              (run origin horizon time sample).physical.registry origin bin marks.1} ≤
        ENNReal.ofReal (Real.exp (-actualBinRate * (Bins.binStart origin bin : ℝ) ^ (11 / 20 : ℝ))) := by
  obtain ⟨origin₀, ho, hcapacity⟩ := eventually_run_fixed_bin_capacity
  refine ⟨origin₀, ho, ?_⟩
  intro origin horigin horizon time sample bin
  by_cases hinput : inputFailure (run origin horizon time sample).physical.registry origin bin = none
  · simp only [hinput, true_and]
    rw [sourceLaw_quota_section]
    letI := Concentration.uniformMarks_probability (BinRevelation.pool (run origin horizon time sample).physical.registry origin bin).card
    have heq : {marks | (9 / 10 : ℝ) * Bins.binLength (Bins.binStart origin bin) ≤
        quotaTotal (BinRevelation.pool (run origin horizon time sample).physical.registry origin bin)
          (run origin horizon time sample).physical.registry origin bin marks} =ᵐ[
            Concentration.uniformMarks (BinRevelation.pool (run origin horizon time sample).physical.registry origin bin).card]
      {marks | (9 / 10 : ℝ) * Bins.binLength (Bins.binStart origin bin) ≤
        poolQuotaTotal (run origin horizon time sample).physical.registry origin bin marks} := by
      filter_upwards [uniformMarks_unitMark_ae (BinRevelation.pool (run origin horizon time sample).physical.registry origin bin).card]
        with marks hm
      change ((9 / 10 : ℝ) * Bins.binLength (Bins.binStart origin bin) ≤
        quotaTotal (BinRevelation.pool (run origin horizon time sample).physical.registry origin bin)
          (run origin horizon time sample).physical.registry origin bin marks) = _
      rw [quotaTotal_actual_pool, funext hm]
      rfl
    rw [measure_congr heq]
    have htail := hcapacity origin horigin horizon time sample bin hinput
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
      (by simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using htail)
  · simp only [hinput, false_and, Set.setOf_false, measure_empty, zero_le]

end
end TailPacking.RuntimeBinProbability
