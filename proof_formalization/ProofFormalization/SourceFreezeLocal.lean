import ProofFormalization.SourceFreeze

namespace TailPacking.SourceFreeze

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
local instance localFreezePermutationMeasurableSpace (size : ℕ) : MeasurableSpace (Equiv.Perm (Fin size)) := ⊤

/-- Only histories in the freeze event need to have avoided the actual source requests.
No global choice of frozen geometry or earliest-revelation function is required. -/
theorem frozen_source_probability_on_event {Job Bin : Type*} [Fintype Job] [Fintype Bin]
    (keys : Job ⊕ Bin → ℕ) (hinjective : Function.Injective keys) (size : Bin → ℕ)
    (decision : QueryMachine.Decision) (hmeas : ∀ t, Measurable (decision t)) (t : ℕ)
    (event : Set (AdaptiveQueries.History t)) (hevent : MeasurableSet event)
    (hnotrequested : ∀ sample, AdaptiveQueries.history (QueryMachine.policy decision) t sample ∈ event →
      ∀ j : Fin t, ∀ i, decision j.val (AdaptiveQueries.history (QueryMachine.policy decision) j.val sample) ≠ some (keys i))
    (bad : Set (AdaptiveQueries.History t × ((Job → ℝ) × (∀ b, Equiv.Perm (Fin (size b))))))
    (hbad : MeasurableSet bad) (error : ℝ≥0∞)
    (hsection : ∀ h ∈ event, PoolSampling.sourceLaw Job size (Prod.mk h ⁻¹' bad) ≤ error) :
    AdaptiveQueries.sampleLaw
      ((AdaptiveQueries.history (QueryMachine.policy decision) t) ⁻¹' event ∩
        (fun sample => (AdaptiveQueries.history (QueryMachine.policy decision) t sample,
          PoolSampling.sourceRandomness (QueryMachine.businessKey ∘ keys) size sample)) ⁻¹' bad) ≤
      AdaptiveQueries.sampleLaw ((AdaptiveQueries.history (QueryMachine.policy decision) t) ⁻¹' event) * error := by
  have hunread : AdaptiveQueries.unreadHistoryEvent (QueryMachine.policy decision) t
      (Set.range (QueryMachine.businessKey ∘ keys)) event =
      (AdaptiveQueries.history (QueryMachine.policy decision) t) ⁻¹' event := by
    ext sample
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      rw [Set.range_comp]
      apply (QueryMachine.business_pool_unread_iff decision t sample (Set.range keys)).mpr
      rintro j key ⟨i, rfl⟩
      exact hnotrequested sample h j i
  have h := PoolSampling.unread_source_bad_probability_on_event
    (QueryMachine.businessKey ∘ keys) (QueryMachine.businessKey_injective.comp hinjective) size
    (QueryMachine.policy decision) (QueryMachine.measurable_policy decision hmeas) t
    event hevent bad hbad error hsection
  simpa only [hunread] using h

/-- The earliest physical time may depend on the frozen history. Its causal validity
is needed only on actual trajectories ending in the selected past event. -/
theorem local_causal_frozen_source_probability {Job Bin : Type*} [Fintype Job] [Fintype Bin]
    (keys : Job ⊕ Bin → ℕ) (hinjective : Function.Injective keys) (size : Bin → ℕ)
    (decision : QueryMachine.Decision) (hmeas : ∀ j, Measurable (decision j)) (T t : ℕ)
    (cursor : (j : ℕ) → AdaptiveQueries.History j → ℕ)
    (earliest : AdaptiveQueries.History t → ℕ → ℕ)
    (event : Set (AdaptiveQueries.History t)) (hevent : MeasurableSet event)
    (hpast : ∀ h ∈ event, PastBefore cursor T t h)
    (hfuture : ∀ h ∈ event, ∀ i, T < earliest h (keys i))
    (hcausal : ∀ sample, AdaptiveQueries.history (QueryMachine.policy decision) t sample ∈ event →
      ∀ j : Fin t, ∀ i,
      decision j.val (AdaptiveQueries.history (QueryMachine.policy decision) j.val sample) = some (keys i) →
      earliest (AdaptiveQueries.history (QueryMachine.policy decision) t sample) (keys i) ≤
        cursor j.val (AdaptiveQueries.history (QueryMachine.policy decision) j.val sample))
    (bad : Set (AdaptiveQueries.History t × ((Job → ℝ) × (∀ b, Equiv.Perm (Fin (size b))))))
    (hbad : MeasurableSet bad) (error : ℝ≥0∞)
    (hsection : ∀ h ∈ event, PoolSampling.sourceLaw Job size (Prod.mk h ⁻¹' bad) ≤ error) :
    AdaptiveQueries.sampleLaw
      ((AdaptiveQueries.history (QueryMachine.policy decision) t) ⁻¹' event ∩
        (fun sample => (AdaptiveQueries.history (QueryMachine.policy decision) t sample,
          PoolSampling.sourceRandomness (QueryMachine.businessKey ∘ keys) size sample)) ⁻¹' bad) ≤
      AdaptiveQueries.sampleLaw ((AdaptiveQueries.history (QueryMachine.policy decision) t) ⁻¹' event) * error := by
  apply frozen_source_probability_on_event keys hinjective size decision hmeas t event hevent _ bad hbad error hsection
  intro sample hs j i hrequest
  have hlo := hcausal sample hs j i hrequest
  have hhi := hpast _ hs j
  rw [historyPrefix_actual] at hhi
  exact (not_le_of_gt (hfuture _ hs i)) (hlo.trans hhi)

/-- Local unreadness at countably many mutually exclusive past freeze events. -/
theorem frozen_source_probability_random_query_time_on_event {Job Bin : Type*} [Fintype Job] [Fintype Bin]
    (keys : Job ⊕ Bin → ℕ) (hinjective : Function.Injective keys) (size : Bin → ℕ)
    (decision : QueryMachine.Decision) (hmeas : ∀ t, Measurable (decision t))
    (event : (t : ℕ) → Set (AdaptiveQueries.History t)) (hevent : ∀ t, MeasurableSet (event t))
    (hnotrequested : ∀ t sample, AdaptiveQueries.history (QueryMachine.policy decision) t sample ∈ event t →
      ∀ j : Fin t, ∀ i, decision j.val (AdaptiveQueries.history (QueryMachine.policy decision) j.val sample) ≠ some (keys i))
    (hdisjoint : Pairwise (fun t u => Disjoint
      ((AdaptiveQueries.history (QueryMachine.policy decision) t) ⁻¹' event t)
      ((AdaptiveQueries.history (QueryMachine.policy decision) u) ⁻¹' event u)))
    (bad : (t : ℕ) → Set (AdaptiveQueries.History t × ((Job → ℝ) × (∀ b, Equiv.Perm (Fin (size b))))))
    (hbad : ∀ t, MeasurableSet (bad t)) (error : ℝ≥0∞)
    (hsection : ∀ t h, h ∈ event t → PoolSampling.sourceLaw Job size (Prod.mk h ⁻¹' bad t) ≤ error) :
    AdaptiveQueries.sampleLaw (⋃ t,
      (AdaptiveQueries.history (QueryMachine.policy decision) t) ⁻¹' event t ∩
        (fun sample => (AdaptiveQueries.history (QueryMachine.policy decision) t sample,
          PoolSampling.sourceRandomness (QueryMachine.businessKey ∘ keys) size sample)) ⁻¹' bad t) ≤ error := by
  apply countable_localized_failure_bound AdaptiveQueries.sampleLaw
    (fun t => (AdaptiveQueries.history (QueryMachine.policy decision) t) ⁻¹' event t)
    (fun t => (fun sample => (AdaptiveQueries.history (QueryMachine.policy decision) t sample,
      PoolSampling.sourceRandomness (QueryMachine.businessKey ∘ keys) size sample)) ⁻¹' bad t)
    (fun t => (AdaptiveQueries.measurable_history (QueryMachine.policy decision)
      (QueryMachine.measurable_policy decision hmeas) t) (hevent t)) hdisjoint error
  intro t
  exact frozen_source_probability_on_event keys hinjective size decision hmeas t
    (event t) (hevent t) (hnotrequested t) (bad t) (hbad t) error (hsection t)

/-- Both the query count and all finite source labels/capacities may be selected
by a countable partition of past histories. Continuous geometric parameters may
still enter the history-dependent bad-event sections. -/
theorem frozen_source_probability_countable_cases {Case : Type*} [Countable Case]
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
    (hsection : ∀ c h, h ∈ event c →
      PoolSampling.sourceLaw (Fin (jobs c)) (size c) (Prod.mk h ⁻¹' bad c) ≤ error) :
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
  exact frozen_source_probability_on_event (keys c) (hkeys c) (size c) decision hmeas (time c)
    (event c) (hevent c) (hnotrequested c) (bad c) (hbad c) error (hsection c)

end
end TailPacking.SourceFreeze
