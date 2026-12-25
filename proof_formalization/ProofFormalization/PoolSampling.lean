import ProofFormalization.UnreadPools
import ProofFormalization.FiniteSampling

/-! Actual source-pool job marks and independent bin permutations, all generated
from disjoint natural-number coordinates of the one countable product space. -/

namespace TailPacking.PoolSampling

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

local instance permutationMeasurableSpace (size : ℕ) :
    MeasurableSpace (Equiv.Perm (Fin size)) := ⊤

def permutationsFromMarks {Bin : Type*} (size : Bin → ℕ) (marks : Bin → ℝ) :
    ∀ bin, Equiv.Perm (Fin (size bin)) :=
  fun bin => FiniteSampling.samplePermutation (size bin) (marks bin)

theorem measurable_permutationsFromMarks {Bin : Type*} (size : Bin → ℕ) :
    Measurable (permutationsFromMarks size) :=
  measurable_pi_iff.mpr (fun bin => (FiniteSampling.measurable_samplePermutation (size bin)).comp
    (measurable_pi_apply bin))

theorem permutationsFromMarks_law {Bin : Type*} [Fintype Bin] (size : Bin → ℕ) :
    (Measure.pi (fun _ : Bin => AdaptiveQueries.uniformLaw)).map (permutationsFromMarks size) =
      PermutationConcentration.binPermutationLaw size := by
  have h := Measure.pi_map_pi (μ := fun _ : Bin => AdaptiveQueries.uniformLaw)
    (fun bin => (FiniteSampling.measurable_samplePermutation (size bin)).aemeasurable)
  simpa only [FiniteSampling.samplePermutation_uniformLaw] using h

def sourceFromMarks {Job Bin : Type*} (size : Bin → ℕ) (marks : Job ⊕ Bin → ℝ) :
    (Job → ℝ) × (∀ bin, Equiv.Perm (Fin (size bin))) :=
  (fun job => marks (Sum.inl job),
    fun bin => FiniteSampling.samplePermutation (size bin) (marks (Sum.inr bin)))

def sourceLaw (Job : Type*) {Bin : Type*} [Fintype Job] [Fintype Bin] (size : Bin → ℕ) :
    Measure ((Job → ℝ) × (∀ bin, Equiv.Perm (Fin (size bin)))) :=
  (Measure.pi (fun _ : Job => AdaptiveQueries.uniformLaw)).prod
    (PermutationConcentration.binPermutationLaw size)

instance sourceLaw_probability (Job : Type*) {Bin : Type*} [Fintype Job] [Fintype Bin]
    (size : Bin → ℕ) : IsProbabilityMeasure (sourceLaw Job size) := by
  unfold sourceLaw
  infer_instance

theorem measurable_sourceFromMarks {Job Bin : Type*} (size : Bin → ℕ) :
    Measurable (sourceFromMarks (Job := Job) size) :=
  (measurable_pi_iff.mpr (fun job => measurable_pi_apply (Sum.inl job))).prodMk
    (measurable_pi_iff.mpr (fun bin =>
      (FiniteSampling.measurable_samplePermutation (size bin)).comp
        (measurable_pi_apply (Sum.inr bin))))

theorem sourceFromMarks_law {Job Bin : Type*} [Fintype Job] [Fintype Bin] (size : Bin → ℕ) :
    (Measure.pi (fun _ : Job ⊕ Bin => AdaptiveQueries.uniformLaw)).map (sourceFromMarks size) =
      sourceLaw Job size := by
  have hsplit := (measurePreserving_sumPiEquivProdPi
    (fun _ : Job ⊕ Bin => AdaptiveQueries.uniformLaw)).map_eq
  have hcomp : sourceFromMarks (Job := Job) size =
      Prod.map id (permutationsFromMarks size) ∘
        MeasurableEquiv.sumPiEquivProdPi (fun _ : Job ⊕ Bin => ℝ) := rfl
  rw [hcomp, ← Measure.map_map (measurable_id.prodMap (measurable_permutationsFromMarks size))
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Job ⊕ Bin => ℝ)).measurable, hsplit,
    ← Measure.map_prod_map _ _ measurable_id (measurable_permutationsFromMarks size),
    Measure.map_id, permutationsFromMarks_law]
  rfl

def sourceRandomness {Job Bin : Type*} (keys : Job ⊕ Bin → ℕ) (size : Bin → ℕ)
    (sample : AdaptiveQueries.Sample) :
    (Job → ℝ) × (∀ bin, Equiv.Perm (Fin (size bin))) :=
  sourceFromMarks size (AdaptiveQueries.indexedMarks keys sample)

theorem measurable_sourceRandomness {Job Bin : Type*} (keys : Job ⊕ Bin → ℕ) (size : Bin → ℕ) :
    Measurable (sourceRandomness keys size) :=
  (measurable_sourceFromMarks size).comp (AdaptiveQueries.measurable_indexedMarks keys)

theorem sourceRandomness_law {Job Bin : Type*} [Fintype Job] [Fintype Bin]
    (keys : Job ⊕ Bin → ℕ) (hinjective : Function.Injective keys) (size : Bin → ℕ) :
    AdaptiveQueries.sampleLaw.map (sourceRandomness keys size) = sourceLaw Job size := by
  change AdaptiveQueries.sampleLaw.map
    (sourceFromMarks size ∘ AdaptiveQueries.indexedMarks keys) = _
  rw [← Measure.map_map (measurable_sourceFromMarks size)
    (AdaptiveQueries.measurable_indexedMarks keys),
    AdaptiveQueries.indexedMarks_law keys hinjective, sourceFromMarks_law]

theorem unread_source_restrict_map {Job Bin : Type*} [Fintype Job] [Fintype Bin]
    (keys : Job ⊕ Bin → ℕ) (hinjective : Function.Injective keys) (size : Bin → ℕ)
    (policy : AdaptiveQueries.Policy) (hmeas : ∀ time, Measurable (policy time)) (time : ℕ)
    (event : Set (AdaptiveQueries.History time)) (hevent : MeasurableSet event) :
    (AdaptiveQueries.sampleLaw.restrict
      (AdaptiveQueries.unreadHistoryEvent policy time (Set.range keys) event)).map
        (sourceRandomness keys size) =
      AdaptiveQueries.sampleLaw (AdaptiveQueries.unreadHistoryEvent policy time (Set.range keys) event) •
        sourceLaw Job size := by
  change Measure.map (sourceFromMarks size ∘ AdaptiveQueries.indexedMarks keys) _ = _
  rw [← Measure.map_map (measurable_sourceFromMarks size)
    (AdaptiveQueries.measurable_indexedMarks keys),
    AdaptiveQueries.unread_indexed_pool_restrict_map keys hinjective policy hmeas time event hevent,
    Measure.map_smul, sourceFromMarks_law]

theorem unread_source_history_joint_law {Job Bin : Type*} [Fintype Job] [Fintype Bin]
    (keys : Job ⊕ Bin → ℕ) (hinjective : Function.Injective keys) (size : Bin → ℕ)
    (policy : AdaptiveQueries.Policy) (hmeas : ∀ time, Measurable (policy time)) (time : ℕ)
    (event : Set (AdaptiveQueries.History time)) (hevent : MeasurableSet event) :
    (AdaptiveQueries.sampleLaw.restrict
      (AdaptiveQueries.unreadHistoryEvent policy time (Set.range keys) event)).map
        (fun sample => (AdaptiveQueries.history policy time sample, sourceRandomness keys size sample)) =
      ((AdaptiveQueries.sampleLaw.restrict
        (AdaptiveQueries.unreadHistoryEvent policy time (Set.range keys) event)).map
          (AdaptiveQueries.history policy time)).prod (sourceLaw Job size) := by
  change Measure.map (Prod.map id (sourceFromMarks size) ∘
    (fun sample => (AdaptiveQueries.history policy time sample, AdaptiveQueries.indexedMarks keys sample))) _ = _
  rw [← Measure.map_map (measurable_id.prodMap (measurable_sourceFromMarks size))
    ((AdaptiveQueries.measurable_history policy hmeas time).prodMk
      (AdaptiveQueries.measurable_indexedMarks keys)),
    AdaptiveQueries.unread_indexed_pool_history_joint_law keys hinjective policy hmeas time event hevent,
    ← Measure.map_prod_map _ _ measurable_id (measurable_sourceFromMarks size), Measure.map_id,
    sourceFromMarks_law]

/-- Transfer a proved fixed-pool bound to an adaptive frozen-history event.
The hypothesis is a bound for every deterministic history section; independence
of the actual adaptive pool is proved above, rather than required here. -/
theorem unread_source_bad_probability {Job Bin : Type*} [Fintype Job] [Fintype Bin]
    (keys : Job ⊕ Bin → ℕ) (hinjective : Function.Injective keys) (size : Bin → ℕ)
    (policy : AdaptiveQueries.Policy) (hmeas : ∀ time, Measurable (policy time)) (time : ℕ)
    (event : Set (AdaptiveQueries.History time)) (hevent : MeasurableSet event)
    (bad : Set (AdaptiveQueries.History time ×
      ((Job → ℝ) × (∀ bin, Equiv.Perm (Fin (size bin)))))) (hbad : MeasurableSet bad)
    (error : ℝ≥0∞) (hbound : ∀ transcript, sourceLaw Job size (Prod.mk transcript ⁻¹' bad) ≤ error) :
    AdaptiveQueries.sampleLaw (AdaptiveQueries.unreadHistoryEvent policy time (Set.range keys) event ∩
      (fun sample => (AdaptiveQueries.history policy time sample, sourceRandomness keys size sample)) ⁻¹' bad) ≤
      AdaptiveQueries.sampleLaw (AdaptiveQueries.unreadHistoryEvent policy time (Set.range keys) event) * error := by
  have hjoint := (AdaptiveQueries.measurable_history policy hmeas time).prodMk
    (measurable_sourceRandomness keys size)
  rw [Set.inter_comm, ← Measure.restrict_apply (hjoint hbad),
    ← Measure.map_apply hjoint hbad,
    unread_source_history_joint_law keys hinjective size policy hmeas time event hevent,
    Measure.prod_apply hbad]
  calc
    _ ≤ ∫⁻ _, error ∂((AdaptiveQueries.sampleLaw.restrict
        (AdaptiveQueries.unreadHistoryEvent policy time (Set.range keys) event)).map
          (AdaptiveQueries.history policy time)) := lintegral_mono hbound
    _ = _ := by
      rw [lintegral_const, Measure.map_apply (AdaptiveQueries.measurable_history policy hmeas time)
        MeasurableSet.univ]
      simp [mul_comm]

/-- A version requiring the deterministic section estimate only on histories in
the freezing event, where the geometric validity conditions are available. -/
theorem unread_source_bad_probability_on_event {Job Bin : Type*} [Fintype Job] [Fintype Bin]
    (keys : Job ⊕ Bin → ℕ) (hinjective : Function.Injective keys) (size : Bin → ℕ)
    (policy : AdaptiveQueries.Policy) (hmeas : ∀ time, Measurable (policy time)) (time : ℕ)
    (event : Set (AdaptiveQueries.History time)) (hevent : MeasurableSet event)
    (bad : Set (AdaptiveQueries.History time ×
      ((Job → ℝ) × (∀ bin, Equiv.Perm (Fin (size bin)))))) (hbad : MeasurableSet bad)
    (error : ℝ≥0∞)
    (hbound : ∀ transcript ∈ event, sourceLaw Job size (Prod.mk transcript ⁻¹' bad) ≤ error) :
    AdaptiveQueries.sampleLaw (AdaptiveQueries.unreadHistoryEvent policy time (Set.range keys) event ∩
      (fun sample => (AdaptiveQueries.history policy time sample, sourceRandomness keys size sample)) ⁻¹' bad) ≤
      AdaptiveQueries.sampleLaw (AdaptiveQueries.unreadHistoryEvent policy time (Set.range keys) event) * error := by
  let gated := (Prod.fst ⁻¹' event) ∩ bad
  have hgate : MeasurableSet gated := (measurable_fst hevent).inter hbad
  have hsection : ∀ transcript, sourceLaw Job size (Prod.mk transcript ⁻¹' gated) ≤ error := by
    intro transcript
    by_cases hin : transcript ∈ event
    · have heq : Prod.mk transcript ⁻¹' gated = Prod.mk transcript ⁻¹' bad := by
        ext value
        simp [gated, hin]
      rw [heq]
      exact hbound transcript hin
    · have heq : Prod.mk transcript ⁻¹' gated = ∅ := by
        ext value
        simp [gated, hin]
      rw [heq, measure_empty]
      exact bot_le
  have h := unread_source_bad_probability keys hinjective size policy hmeas time event hevent
    gated hgate error hsection
  have heq : AdaptiveQueries.unreadHistoryEvent policy time (Set.range keys) event ∩
      (fun sample => (AdaptiveQueries.history policy time sample, sourceRandomness keys size sample)) ⁻¹' gated =
      AdaptiveQueries.unreadHistoryEvent policy time (Set.range keys) event ∩
      (fun sample => (AdaptiveQueries.history policy time sample, sourceRandomness keys size sample)) ⁻¹' bad := by
    ext sample
    simp only [Set.mem_inter_iff, Set.mem_preimage, gated, AdaptiveQueries.unreadHistoryEvent,
      Set.mem_setOf_eq]
    tauto
  rwa [heq] at h

end
end TailPacking.PoolSampling
