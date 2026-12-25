import ProofFormalization.SourceFreezeLocal

/-! Section estimates are needed only on actual history distributions. -/
namespace TailPacking.SourceFreeze

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
local instance aeFreezePermutationMeasurableSpace (size : ℕ) : MeasurableSpace (Equiv.Perm (Fin size)) := ⊤

/-- The actual unread-source joint law transfers section bounds proved on real trajectories.
It does not demand geometric validity for arbitrary unrealizable transcripts. -/
theorem unread_source_probability_actual_sections {Job Bin : Type*} [Fintype Job] [Fintype Bin]
    (keys : Job ⊕ Bin → ℕ) (hinjective : Function.Injective keys) (size : Bin → ℕ)
    (policy : AdaptiveQueries.Policy) (hmeas : ∀ time, Measurable (policy time)) (time : ℕ)
    (event : Set (AdaptiveQueries.History time)) (hevent : MeasurableSet event)
    (bad : Set (AdaptiveQueries.History time × ((Job → ℝ) × (∀ b, Equiv.Perm (Fin (size b))))))
    (hbad : MeasurableSet bad) (error : ℝ≥0∞)
    (hbound : ∀ sample, sample ∈ AdaptiveQueries.unreadHistoryEvent policy time (Set.range keys) event →
      PoolSampling.sourceLaw Job size (Prod.mk (AdaptiveQueries.history policy time sample) ⁻¹' bad) ≤ error) :
    AdaptiveQueries.sampleLaw (AdaptiveQueries.unreadHistoryEvent policy time (Set.range keys) event ∩
      (fun sample => (AdaptiveQueries.history policy time sample, PoolSampling.sourceRandomness keys size sample)) ⁻¹' bad) ≤
      AdaptiveQueries.sampleLaw (AdaptiveQueries.unreadHistoryEvent policy time (Set.range keys) event) * error := by
  have hh := AdaptiveQueries.measurable_history policy hmeas time
  have hsource := PoolSampling.measurable_sourceRandomness keys size
  have hsection : ∀ᵐ transcript ∂((AdaptiveQueries.sampleLaw.restrict
      (AdaptiveQueries.unreadHistoryEvent policy time (Set.range keys) event)).map
        (AdaptiveQueries.history policy time)),
      PoolSampling.sourceLaw Job size (Prod.mk transcript ⁻¹' bad) ≤ error := by
    apply (ae_map_iff hh.aemeasurable
      (measurableSet_le (measurable_measure_prodMk_left hbad) measurable_const)).mpr
    filter_upwards [ae_restrict_mem (AdaptiveQueries.measurableSet_unreadHistoryEvent policy hmeas time
      (Set.range keys) event hevent)] with sample hs
    exact hbound sample hs
  rw [Set.inter_comm, ← Measure.restrict_apply ((hh.prodMk hsource) hbad),
    ← Measure.map_apply (hh.prodMk hsource) hbad,
    PoolSampling.unread_source_history_joint_law keys hinjective size policy hmeas time event hevent,
    Measure.prod_apply hbad]
  calc
    _ ≤ ∫⁻ _, error ∂((AdaptiveQueries.sampleLaw.restrict
      (AdaptiveQueries.unreadHistoryEvent policy time (Set.range keys) event)).map
        (AdaptiveQueries.history policy time)) := lintegral_mono_ae hsection
    _ = _ := by
      rw [lintegral_const, Measure.map_apply hh MeasurableSet.univ]
      simp [mul_comm]

theorem frozen_source_probability_actual_sections {Job Bin : Type*} [Fintype Job] [Fintype Bin]
    (keys : Job ⊕ Bin → ℕ) (hinjective : Function.Injective keys) (size : Bin → ℕ)
    (decision : QueryMachine.Decision) (hmeas : ∀ t, Measurable (decision t)) (time : ℕ)
    (event : Set (AdaptiveQueries.History time)) (hevent : MeasurableSet event)
    (hnotrequested : ∀ sample, AdaptiveQueries.history (QueryMachine.policy decision) time sample ∈ event →
      ∀ j : Fin time, ∀ i, decision j.val (AdaptiveQueries.history (QueryMachine.policy decision) j.val sample) ≠ some (keys i))
    (bad : Set (AdaptiveQueries.History time × ((Job → ℝ) × (∀ b, Equiv.Perm (Fin (size b))))))
    (hbad : MeasurableSet bad) (error : ℝ≥0∞)
    (hbound : ∀ sample, AdaptiveQueries.history (QueryMachine.policy decision) time sample ∈ event →
      PoolSampling.sourceLaw Job size
        (Prod.mk (AdaptiveQueries.history (QueryMachine.policy decision) time sample) ⁻¹' bad) ≤ error) :
    AdaptiveQueries.sampleLaw
      ((AdaptiveQueries.history (QueryMachine.policy decision) time) ⁻¹' event ∩
        (fun sample => (AdaptiveQueries.history (QueryMachine.policy decision) time sample,
          PoolSampling.sourceRandomness (QueryMachine.businessKey ∘ keys) size sample)) ⁻¹' bad) ≤
      AdaptiveQueries.sampleLaw ((AdaptiveQueries.history (QueryMachine.policy decision) time) ⁻¹' event) * error := by
  have hunread : AdaptiveQueries.unreadHistoryEvent (QueryMachine.policy decision) time
      (Set.range (QueryMachine.businessKey ∘ keys)) event =
      (AdaptiveQueries.history (QueryMachine.policy decision) time) ⁻¹' event := by
    ext sample
    constructor
    · exact fun hs => hs.1
    · intro hs
      refine ⟨hs, ?_⟩
      rw [Set.range_comp]
      apply (QueryMachine.business_pool_unread_iff decision time sample (Set.range keys)).mpr
      rintro j key ⟨i, rfl⟩
      exact hnotrequested sample hs j i
  have h := unread_source_probability_actual_sections
    (QueryMachine.businessKey ∘ keys) (QueryMachine.businessKey_injective.comp hinjective) size
    (QueryMachine.policy decision) (QueryMachine.measurable_policy decision hmeas) time event hevent bad hbad error
    (fun sample hs => hbound sample hs.1)
  simpa only [hunread] using h

/-- Both the query count and all finite source labels/capacities may be selected
by a countable partition of past histories. Continuous geometric parameters may
still enter the history-dependent bad-event sections. -/
theorem frozen_source_probability_countable_actual_cases {Case : Type*} [Countable Case]
    (jobs bins time : Case → ℕ)
    (keys : (c : Case) → Fin (jobs c) ⊕ Fin (bins c) → ℕ)
    (hkeys : ∀ c, Function.Injective (keys c)) (size : (c : Case) → Fin (bins c) → ℕ)
    (decision : QueryMachine.Decision) (hmeas : ∀ t, Measurable (decision t))
    (event : (c : Case) → Set (AdaptiveQueries.History (time c)))
    (hevent : ∀ c, MeasurableSet (event c))
    (hnotrequested : ∀ c sample,
      AdaptiveQueries.history (QueryMachine.policy decision) (time c) sample ∈ event c →
      ∀ j : Fin (time c), ∀ i,
      decision j.val (AdaptiveQueries.history (QueryMachine.policy decision) j.val sample) ≠ some (keys c i))
    (hdisjoint : Pairwise (fun c d => Disjoint
      ((AdaptiveQueries.history (QueryMachine.policy decision) (time c)) ⁻¹' event c)
      ((AdaptiveQueries.history (QueryMachine.policy decision) (time d)) ⁻¹' event d)))
    (bad : (c : Case) → Set (AdaptiveQueries.History (time c) ×
      ((Fin (jobs c) → ℝ) × (∀ b, Equiv.Perm (Fin (size c b))))))
    (hbad : ∀ c, MeasurableSet (bad c)) (error : ℝ≥0∞)
    (hsection : ∀ c sample,
      AdaptiveQueries.history (QueryMachine.policy decision) (time c) sample ∈ event c →
      PoolSampling.sourceLaw (Fin (jobs c)) (size c)
        (Prod.mk (AdaptiveQueries.history (QueryMachine.policy decision) (time c) sample) ⁻¹' bad c) ≤ error) :
    AdaptiveQueries.sampleLaw (⋃ c,
      (AdaptiveQueries.history (QueryMachine.policy decision) (time c)) ⁻¹' event c ∩
        (fun sample => (AdaptiveQueries.history (QueryMachine.policy decision) (time c) sample,
          PoolSampling.sourceRandomness (QueryMachine.businessKey ∘ keys c) (size c) sample)) ⁻¹' bad c) ≤ error := by
  apply countable_localized_failure_bound AdaptiveQueries.sampleLaw
    (fun c => (AdaptiveQueries.history (QueryMachine.policy decision) (time c)) ⁻¹' event c)
    (fun c => (fun sample => (AdaptiveQueries.history (QueryMachine.policy decision) (time c) sample,
      PoolSampling.sourceRandomness (QueryMachine.businessKey ∘ keys c) (size c) sample)) ⁻¹' bad c)
    (fun c => (AdaptiveQueries.measurable_history (QueryMachine.policy decision)
      (QueryMachine.measurable_policy decision hmeas) (time c)) (hevent c)) hdisjoint error
  intro c
  exact frozen_source_probability_actual_sections (keys c) (hkeys c) (size c) decision hmeas (time c)
    (event c) (hevent c) (hnotrequested c) (bad c) (hbad c) error (hsection c)


end
end TailPacking.SourceFreeze
