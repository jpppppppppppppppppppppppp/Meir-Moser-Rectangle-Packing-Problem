import ProofFormalization.SourceFreezeLocal

namespace TailPacking.SourceFreeze

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
local instance physicalFreezePermutationMeasurableSpace (size : ℕ) : MeasurableSpace (Equiv.Perm (Fin size)) := ⊤

/-- A physical hitting event expressed entirely as a predicate of the recorded history. -/
def FirstReached (cursor : (t : ℕ) → AdaptiveQueries.History t → ℕ) (T t : ℕ)
    (h : AdaptiveQueries.History t) : Prop :=
  T ≤ cursor t h ∧ ∀ j : Fin t, cursor j.val (historyPrefix h j.val (Nat.le_of_lt j.isLt)) < T

theorem measurableSet_firstReached (cursor : (t : ℕ) → AdaptiveQueries.History t → ℕ)
    (hmeas : ∀ t, Measurable (cursor t)) (T t : ℕ) :
    MeasurableSet {h | FirstReached cursor T t h} := by
  unfold FirstReached
  apply (measurableSet_le measurable_const (hmeas t)).inter
  change MeasurableSet {h | ∀ j : Fin t, cursor j.val (historyPrefix h j.val (Nat.le_of_lt j.isLt)) < T}
  rw [setOf_forall]
  apply MeasurableSet.iInter
  intro j
  exact measurableSet_lt ((hmeas j.val).comp (measurable_historyPrefix (Nat.le_of_lt j.isLt))) measurable_const

theorem FirstReached.pastBefore {cursor : (t : ℕ) → AdaptiveQueries.History t → ℕ}
    {T t : ℕ} {h : AdaptiveQueries.History t} (hf : FirstReached cursor T t h) :
    PastBefore cursor T t h := fun j => (hf.2 j).le

/-- Distinct first-hitting query counts are mutually exclusive, even without monotonicity. -/
theorem firstReached_events_disjoint (policy : AdaptiveQueries.Policy)
    (cursor : (t : ℕ) → AdaptiveQueries.History t → ℕ) (T : ℕ) :
    Pairwise (fun t u => Disjoint
      ((AdaptiveQueries.history policy t) ⁻¹' {h | FirstReached cursor T t h})
      ((AdaptiveQueries.history policy u) ⁻¹' {h | FirstReached cursor T u h})) := by
  intro t u htu
  apply Set.disjoint_left.mpr
  intro sample ht hu
  rcases lt_or_gt_of_ne htu with hlt | hlt
  · have hp := hu.2 ⟨t, hlt⟩
    rw [historyPrefix_actual] at hp
    exact (not_lt_of_ge ht.1) hp
  · have hp := ht.2 ⟨u, hlt⟩
    rw [historyPrefix_actual] at hp
    exact (not_lt_of_ge hu.1) hp

/-- Every actual trajectory reaching T belongs to a finite first-hitting case. -/
theorem exists_firstReached_of_reaches (policy : AdaptiveQueries.Policy)
    (cursor : (t : ℕ) → AdaptiveQueries.History t → ℕ) (T n : ℕ)
    (sample : AdaptiveQueries.Sample) (hreaches : T ≤ cursor n (AdaptiveQueries.history policy n sample)) :
    ∃ t ≤ n, FirstReached cursor T t (AdaptiveQueries.history policy t sample) := by
  have hex : ∃ t, T ≤ cursor t (AdaptiveQueries.history policy t sample) := ⟨n, hreaches⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hreaches, Nat.find_spec hex, ?_⟩
  intro j
  rw [historyPrefix_actual]
  exact lt_of_not_ge (Nat.find_min hex j.isLt)

/-- A step of at most one cannot jump over a natural-number freezing level. -/
theorem FirstReached.cursor_eq {policy : AdaptiveQueries.Policy}
    {cursor : (t : ℕ) → AdaptiveQueries.History t → ℕ} {T t : ℕ}
    {sample : AdaptiveQueries.Sample}
    (hfirst : FirstReached cursor T t (AdaptiveQueries.history policy t sample))
    (hstart : cursor 0 (AdaptiveQueries.history policy 0 sample) ≤ T)
    (hstep : ∀ j, cursor (j + 1) (AdaptiveQueries.history policy (j + 1) sample) ≤
      cursor j (AdaptiveQueries.history policy j sample) + 1) :
    cursor t (AdaptiveQueries.history policy t sample) = T := by
  apply le_antisymm _ hfirst.1
  cases t with
  | zero => exact hstart
  | succ j =>
      have hp := hfirst.2 ⟨j, Nat.lt_succ_self j⟩
      rw [historyPrefix_actual] at hp
      change cursor j (AdaptiveQueries.history policy j sample) < T at hp
      have hs := hstep j
      omega

/-- First hitting partitions precisely the trajectories that ever reach T. -/
theorem iUnion_firstReached (policy : AdaptiveQueries.Policy)
    (cursor : (t : ℕ) → AdaptiveQueries.History t → ℕ) (T : ℕ) :
    (⋃ t, (AdaptiveQueries.history policy t) ⁻¹' {h | FirstReached cursor T t h}) =
      {sample | ∃ n, T ≤ cursor n (AdaptiveQueries.history policy n sample)} := by
  ext sample
  constructor
  · intro h
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp h
    exact ⟨t, ht.1⟩
  · rintro ⟨n, hn⟩
    obtain ⟨t, _, ht⟩ := exists_firstReached_of_reaches policy cursor T n sample hn
    exact Set.mem_iUnion.mpr ⟨t, ht⟩

/-- Probability transfer at the actual first physical freeze, with arbitrary extra
past checks. The mutually exclusive query-count partition is proved internally. -/
theorem frozen_source_probability_at_firstReached {Job Bin : Type*} [Fintype Job] [Fintype Bin]
    (keys : Job ⊕ Bin → ℕ) (hkeys : Function.Injective keys) (size : Bin → ℕ)
    (decision : QueryMachine.Decision) (hmeas : ∀ t, Measurable (decision t))
    (cursor : (t : ℕ) → AdaptiveQueries.History t → ℕ) (hcursor : ∀ t, Measurable (cursor t)) (T : ℕ)
    (event : (t : ℕ) → Set (AdaptiveQueries.History t)) (hevent : ∀ t, MeasurableSet (event t))
    (hnotrequested : ∀ t sample,
      FirstReached cursor T t (AdaptiveQueries.history (QueryMachine.policy decision) t sample) →
      AdaptiveQueries.history (QueryMachine.policy decision) t sample ∈ event t →
      ∀ j : Fin t, ∀ i, decision j.val (AdaptiveQueries.history (QueryMachine.policy decision) j.val sample) ≠ some (keys i))
    (bad : (t : ℕ) → Set (AdaptiveQueries.History t × ((Job → ℝ) × (∀ b, Equiv.Perm (Fin (size b))))))
    (hbad : ∀ t, MeasurableSet (bad t)) (error : ℝ≥0∞)
    (hsection : ∀ t h, FirstReached cursor T t h → h ∈ event t →
      PoolSampling.sourceLaw Job size (Prod.mk h ⁻¹' bad t) ≤ error) :
    AdaptiveQueries.sampleLaw (⋃ t,
      (AdaptiveQueries.history (QueryMachine.policy decision) t) ⁻¹'
          ({h | FirstReached cursor T t h} ∩ event t) ∩
        (fun sample => (AdaptiveQueries.history (QueryMachine.policy decision) t sample,
          PoolSampling.sourceRandomness (QueryMachine.businessKey ∘ keys) size sample)) ⁻¹' bad t) ≤ error := by
  apply frozen_source_probability_random_query_time_on_event keys hkeys size decision hmeas
    (fun t => {h | FirstReached cursor T t h} ∩ event t)
    (fun t => (measurableSet_firstReached cursor hcursor T t).inter (hevent t))
    (fun t sample hs => hnotrequested t sample hs.1 hs.2) _ bad hbad error
    (fun t h hs => hsection t h hs.1 hs.2)
  intro t u htu
  exact (firstReached_events_disjoint (QueryMachine.policy decision) cursor T htu).mono
    (fun _ h => h.1) (fun _ h => h.1)

end
end TailPacking.SourceFreeze
