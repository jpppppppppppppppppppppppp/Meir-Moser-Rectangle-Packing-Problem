import ProofFormalization.RuntimeBinProbabilityData

/-! A countable disjoint partition by actual first freeze time and finite pool. -/
namespace TailPacking.RuntimeBinProbability

open Set MeasureTheory ProbabilityTheory PackingState Scheduling ConstructionRuntime
  ConstructionRuntimeMeasurability ProtocolMeasurability PhysicalMeasurability

noncomputable section
set_option maxHeartbeats 800000
attribute [local irreducible] Bins.binStart Bins.binLength
local instance casePermutationMeasurableSpace (size : ℕ) : MeasurableSpace (Equiv.Perm (Fin size)) := ⊤

abbrev FreezeCase := ℕ × Finset PieceId
abbrev Randomness (pool : Finset PieceId) :=
  (Fin pool.card → ℝ) × (∀ b : Fin 0, Equiv.Perm (Fin (emptySizes b)))

def freezeEvent (origin horizon bin : ℕ) (c : FreezeCase) : Set (AdaptiveQueries.History c.1) :=
  {history | SourceFreeze.FirstReached (historyCursor origin horizon)
      (binFreezeTime (Bins.binStart origin bin)) c.1 history ∧
    BinRevelation.pool (historyState origin horizon c.1 history).physical.registry origin bin = c.2}

theorem measurableSet_freezeEvent (origin horizon bin : ℕ) (c : FreezeCase) :
    MeasurableSet (freezeEvent origin horizon bin c) := by
  apply (SourceFreeze.measurableSet_firstReached (historyCursor origin horizon)
    (measurable_historyCursor origin horizon) _ _).inter
  apply measurableSet_eq_fun _ measurable_const
  exact BinRevelationMeasurability.measurable_pool
    (fun history => (historyState origin horizon c.1 history).physical.registry)
    (fun _ => origin) (fun _ => bin)
    (measurable_physical_registry.comp (measurable_runtime_physical.comp (measurable_historyState origin horizon c.1)))
    measurable_const measurable_const

theorem freezeEvent_disjoint (origin horizon bin : ℕ) : Pairwise (fun c d : FreezeCase => Disjoint
    ((AdaptiveQueries.history (QueryMachine.policy (decision origin horizon)) c.1) ⁻¹' freezeEvent origin horizon bin c)
    ((AdaptiveQueries.history (QueryMachine.policy (decision origin horizon)) d.1) ⁻¹' freezeEvent origin horizon bin d)) := by
  intro c d hne
  rcases c with ⟨time, pool⟩
  rcases d with ⟨otherTime, otherPool⟩
  by_cases ht : time = otherTime
  · subst otherTime
    apply Set.disjoint_left.mpr
    intro sample hc hd
    have hp : pool = otherPool := hc.2.symm.trans hd.2
    exact hne (by simp only [hp])
  · exact (SourceFreeze.firstReached_events_disjoint (QueryMachine.policy (decision origin horizon))
      (historyCursor origin horizon) (binFreezeTime (Bins.binStart origin bin)) ht).mono
      (fun _ h => h.1) (fun _ h => h.1)

def badSection (origin horizon bin : ℕ) (c : FreezeCase) :
    Set (AdaptiveQueries.History c.1 × Randomness c.2) :=
  {input | inputFailure (historyState origin horizon c.1 input.1).physical.registry origin bin = none ∧
    (9 / 10 : ℝ) * Bins.binLength (Bins.binStart origin bin) ≤
      quotaTotal c.2 (historyState origin horizon c.1 input.1).physical.registry origin bin input.2.1}

theorem measurableSet_badSection (origin horizon bin : ℕ) (c : FreezeCase) :
    MeasurableSet (badSection origin horizon bin c) := by
  have hr : Measurable (fun input : AdaptiveQueries.History c.1 × Randomness c.2 =>
      (historyState origin horizon c.1 input.1).physical.registry) :=
    measurable_physical_registry.comp (measurable_runtime_physical.comp
      ((measurable_historyState origin horizon c.1).comp measurable_fst))
  exact (measurableSet_eq_fun ((measurable_inputFailure origin).comp
    (hr.prodMk measurable_const)) measurable_const).inter
      (measurableSet_le measurable_const ((measurable_quotaTotal c.2 origin bin).comp
        (hr.prodMk measurable_snd.fst)))

theorem quotaTotal_sourceRandomness (pool : Finset PieceId) (registry : Registry) (origin bin : ℕ)
    (hpool : BinRevelation.pool registry origin bin = pool) (sample : AdaptiveQueries.Sample) :
    quotaTotal pool registry origin bin
      (PoolSampling.sourceRandomness (QueryMachine.businessKey ∘ keys pool) emptySizes sample).1 =
      (BinRevelation.occupancy registry origin bin (sampleQuotaMark sample) : ℝ) := by
  subst pool
  exact poolQuotaTotal_eq_occupancy registry origin bin (sampleQuotaMark sample)

/-- The event has countably many cases, but their probabilities sum to at most
one. There is no factor counting internal query steps or possible finite pools. -/
theorem eventually_frozen_bin_bad_probability :
    ∃ origin₀ : ℕ, 1 ≤ origin₀ ∧ ∀ origin, origin₀ ≤ origin → ∀ horizon bin,
      AdaptiveQueries.sampleLaw (⋃ c : FreezeCase,
        ((AdaptiveQueries.history (QueryMachine.policy (decision origin horizon)) c.1) ⁻¹'
          freezeEvent origin horizon bin c) ∩
        ((fun sample => (AdaptiveQueries.history (QueryMachine.policy (decision origin horizon)) c.1 sample,
          PoolSampling.sourceRandomness (QueryMachine.businessKey ∘ keys c.2) emptySizes sample)) ⁻¹'
            badSection origin horizon bin c)) ≤
        ENNReal.ofReal (Real.exp (-actualBinRate * (Bins.binStart origin bin : ℝ) ^ (11 / 20 : ℝ))) := by
  obtain ⟨f, hf, hfreeze⟩ := eventually_runtime_bin_freeze
  obtain ⟨p, hp, hprobability⟩ := eventually_actual_quota_section
  refine ⟨max f p, hf.trans (le_max_left _ _), ?_⟩
  intro origin ho horizon bin
  have hof : f ≤ origin := (le_max_left _ _).trans ho
  have hop : p ≤ origin := (le_max_right _ _).trans ho
  apply SourceFreeze.frozen_source_probability_countable_actual_cases
    (fun c : FreezeCase => c.2.card) (fun _ => 0) Prod.fst
    (fun c => keys c.2) (fun c => keys_injective c.2) (fun _ => emptySizes)
    (decision origin horizon)
    (QueryMachine.measurable_stateDecision (initial origin) command (step origin horizon)
      measurable_command (measurable_step origin horizon))
    (freezeEvent origin horizon bin) (measurableSet_freezeEvent origin horizon bin) _
    (freezeEvent_disjoint origin horizon bin)
    (badSection origin horizon bin) (measurableSet_badSection origin horizon bin) _
  · intro c sample hs
    have hpool : BinRevelation.pool (run origin horizon c.1 sample).physical.registry origin bin = c.2 := hs.2
    have h := hprobability origin hop horizon c.1 sample bin
    rw [hpool] at h
    exact h

  · intro c sample hs previous source
    have hpast : ∀ j < c.1, (run origin horizon j sample).physical.cursor <
        binFreezeTime (Bins.binStart origin bin) := by
      intro j hj
      have h := hs.1.2 ⟨j, hj⟩
      rw [SourceFreeze.historyPrefix_actual] at h
      exact h
    have hpool : BinRevelation.pool (run origin horizon c.1 sample).physical.registry origin bin = c.2 := hs.2
    have hnot := (hfreeze origin hof horizon c.1 sample bin).2 hpast
    cases source with
    | inl index =>
      exact hnot (poolKey c.2 index) (by rw [hpool]; exact poolKey_mem c.2 index) previous.val previous.isLt
    | inr index => exact Fin.elim0 index

end
end TailPacking.RuntimeBinProbability
