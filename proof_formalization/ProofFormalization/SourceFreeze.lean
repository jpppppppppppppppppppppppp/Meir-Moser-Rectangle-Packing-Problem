import ProofFormalization.PoolJobQuotas
import ProofFormalization.QueryMachine

namespace TailPacking.SourceFreeze

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
local instance freezePermutationMeasurableSpace (size : ℕ) : MeasurableSpace (Equiv.Perm (Fin size)) := ⊤

/-- A prefix of a recorded query history; this uses only the recorded past. -/
def historyPrefix {t : ℕ} (h : AdaptiveQueries.History t) (j : ℕ) (hj : j ≤ t) : AdaptiveQueries.History j :=
  fun i => h ⟨i.val, lt_of_lt_of_le i.isLt hj⟩

theorem measurable_historyPrefix {t j : ℕ} (hj : j ≤ t) :
    Measurable (fun h : AdaptiveQueries.History t => historyPrefix h j hj) := by
  exact measurable_pi_iff.mpr (fun i => measurable_pi_apply (⟨i.val, lt_of_lt_of_le i.isLt hj⟩ : Fin t))

theorem historyPrefix_actual (p : AdaptiveQueries.Policy) (t j : ℕ) (hj : j ≤ t)
    (sample : AdaptiveQueries.Sample) :
    historyPrefix (AdaptiveQueries.history p t sample) j hj = AdaptiveQueries.history p j sample := by
  induction t with
  | zero =>
      have : j = 0 := by omega
      subst j
      rfl
  | succ t ih =>
      by_cases hjt : j ≤ t
      · have heq : historyPrefix (AdaptiveQueries.history p (t + 1) sample) j hj =
            historyPrefix (AdaptiveQueries.history p t sample) j hjt := by
          funext i
          exact AdaptiveQueries.history_castSucc p t sample ⟨i.val, lt_of_lt_of_le i.isLt hjt⟩
        exact heq.trans (ih hjt)
      · have : j = t + 1 := by omega
        subst j
        rfl

/-- Every issued logical business request occurs after its prescribed earliest physical time.
The time argument counts queries; `cursor` records the distinct physical rectangle index. -/
def CausalRequests (decision : QueryMachine.Decision)
    (cursor : (t : ℕ) → AdaptiveQueries.History t → ℕ) (earliest : ℕ → ℕ) : Prop :=
  ∀ t sample key, decision t (AdaptiveQueries.history (QueryMachine.policy decision) t sample) = some key →
    earliest key ≤ cursor t (AdaptiveQueries.history (QueryMachine.policy decision) t sample)

/-- A purely past condition, with no test involving unused random coordinates. -/
def PastBefore (cursor : (t : ℕ) → AdaptiveQueries.History t → ℕ) (T t : ℕ)
    (h : AdaptiveQueries.History t) : Prop :=
  ∀ j : Fin t, cursor j.val (historyPrefix h j.val (Nat.le_of_lt j.isLt)) ≤ T

theorem measurableSet_pastBefore (cursor : (t : ℕ) → AdaptiveQueries.History t → ℕ)
    (hmeas : ∀ t, Measurable (cursor t)) (T t : ℕ) :
    MeasurableSet {h | PastBefore cursor T t h} := by
  unfold PastBefore
  rw [setOf_forall]
  apply MeasurableSet.iInter
  intro j
  exact measurableSet_le ((hmeas j.val).comp (measurable_historyPrefix (Nat.le_of_lt j.isLt))) measurable_const

/-- The actual cache, dummy queries and repeated logical requests are all covered by
QueryMachine's exact unreadness equivalence. No probabilistic independence is assumed. -/
theorem business_pool_unread_of_causal (decision : QueryMachine.Decision)
    (cursor : (t : ℕ) → AdaptiveQueries.History t → ℕ) (earliest : ℕ → ℕ)
    (hcausal : CausalRequests decision cursor earliest) (T t : ℕ) (pool : Set ℕ)
    (hfuture : ∀ key ∈ pool, T < earliest key) (sample : AdaptiveQueries.Sample)
    (hpast : PastBefore cursor T t (AdaptiveQueries.history (QueryMachine.policy decision) t sample)) :
    AdaptiveQueries.poolUnread (QueryMachine.businessKey '' pool)
      (AdaptiveQueries.history (QueryMachine.policy decision) t sample) := by
  apply (QueryMachine.business_pool_unread_iff decision t sample pool).mpr
  intro j key hkey hrequest
  have hlow := hcausal j.val sample key hrequest
  have hhigh := hpast j
  rw [historyPrefix_actual] at hhigh
  exact (not_le_of_gt (hfuture key hkey)) (hlow.trans hhigh)

/-- Exact separation of creation, physical freeze and first possible source-key revelation. -/
theorem nested_business_pool_unread {Index : Type*} (decision : QueryMachine.Decision)
    (cursor : (t : ℕ) → AdaptiveQueries.History t → ℕ) (earliest : ℕ → ℕ)
    (hcausal : CausalRequests decision cursor earliest) (keys creation binStart : Index → ℕ)
    (S : ℝ) (hS : 100 ≤ S)
    (hcreation : ∀ i, (creation i : ℝ) ≤ (825 / 1000 : ℝ) * S)
    (hbin : ∀ i, (98 / 100 : ℝ) * S ≤ (binStart i : ℝ))
    (hearliest : ∀ i, CausalBounds.revealTime (binStart i) ≤ earliest (keys i))
    (t : ℕ) (sample : AdaptiveQueries.Sample)
    (hpast : PastBefore cursor ⌊(85 / 100 : ℝ) * S⌋₊ t
      (AdaptiveQueries.history (QueryMachine.policy decision) t sample)) :
    (∀ i, creation i < ⌊(85 / 100 : ℝ) * S⌋₊) ∧
    AdaptiveQueries.poolUnread (Set.range (QueryMachine.businessKey ∘ keys))
      (AdaptiveQueries.history (QueryMachine.policy decision) t sample) := by
  have hsep (i : Index) := CausalBounds.nested_band_time_separation hS (hcreation i) (hbin i)
  refine ⟨fun i => (hsep i).1, ?_⟩
  rw [Set.range_comp]
  apply business_pool_unread_of_causal decision cursor earliest hcausal
    ⌊(85 / 100 : ℝ) * S⌋₊ t (Set.range keys) _ sample hpast
  rintro key ⟨i, rfl⟩
  exact (hsep i).2.trans_le (hearliest i)


/-- On a past-measurable physical-freeze event, the unread condition is a theorem,
so the joint law can be applied without adding future-success information to the event. -/
theorem causal_frozen_source_probability {Job Bin : Type*} [Fintype Job] [Fintype Bin]
    (keys : Job ⊕ Bin → ℕ) (hinjective : Function.Injective keys) (size : Bin → ℕ)
    (decision : QueryMachine.Decision) (hmeas : ∀ t, Measurable (decision t))
    (cursor : (t : ℕ) → AdaptiveQueries.History t → ℕ) (earliest : ℕ → ℕ)
    (hcausal : CausalRequests decision cursor earliest) (T t : ℕ)
    (hfuture : ∀ i, T < earliest (keys i))
    (event : Set (AdaptiveQueries.History t)) (hevent : MeasurableSet event)
    (hpast : ∀ h ∈ event, PastBefore cursor T t h)
    (bad : Set (AdaptiveQueries.History t × ((Job → ℝ) × (∀ b, Equiv.Perm (Fin (size b))))))
    (hbad : MeasurableSet bad) (error : ℝ≥0∞)
    (hsection : ∀ h ∈ event, PoolSampling.sourceLaw Job size (Prod.mk h ⁻¹' bad) ≤ error) :
    AdaptiveQueries.sampleLaw
      ((AdaptiveQueries.history (QueryMachine.policy decision) t) ⁻¹' event ∩
        (fun sample => (AdaptiveQueries.history (QueryMachine.policy decision) t sample,
          PoolSampling.sourceRandomness (QueryMachine.businessKey ∘ keys) size sample)) ⁻¹' bad) ≤
      AdaptiveQueries.sampleLaw ((AdaptiveQueries.history (QueryMachine.policy decision) t) ⁻¹' event) * error := by
  have hkeys := QueryMachine.businessKey_injective.comp hinjective
  have hunread : AdaptiveQueries.unreadHistoryEvent (QueryMachine.policy decision) t
      (Set.range (QueryMachine.businessKey ∘ keys)) event =
      (AdaptiveQueries.history (QueryMachine.policy decision) t) ⁻¹' event := by
    ext sample
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      rw [Set.range_comp]
      apply business_pool_unread_of_causal decision cursor earliest hcausal T t (Set.range keys)
        _ sample (hpast _ h)
      rintro key ⟨i, rfl⟩
      exact hfuture i
  have h := PoolSampling.unread_source_bad_probability_on_event
    (QueryMachine.businessKey ∘ keys) hkeys size (QueryMachine.policy decision)
    (QueryMachine.measurable_policy decision hmeas) t event hevent bad hbad error hsection
  simpa only [hunread] using h

/-- A countable collection of mutually exclusive freeze cases pays the error only once.
The weights are the actual probabilities of the past events, not one per query time. -/
theorem countable_localized_failure_bound {Ω Index : Type*} [MeasurableSpace Ω] [Countable Index]
    (prob : Measure Ω) [IsProbabilityMeasure prob] (events failures : Index → Set Ω)
    (hmeas : ∀ i, MeasurableSet (events i)) (hdisjoint : Pairwise (fun i j => Disjoint (events i) (events j)))
    (error : ℝ≥0∞) (hlocal : ∀ i, prob (events i ∩ failures i) ≤ prob (events i) * error) :
    prob (⋃ i, events i ∩ failures i) ≤ error := by
  calc
    _ ≤ ∑' i, prob (events i ∩ failures i) := measure_iUnion_le _
    _ ≤ ∑' i, prob (events i) * error := ENNReal.tsum_le_tsum hlocal
    _ = prob (⋃ i, events i) * error := by rw [ENNReal.tsum_mul_right, ← measure_iUnion hdisjoint hmeas]
    _ ≤ 1 * error := by
      have hm : prob (⋃ i, events i) ≤ (1 : ℝ≥0∞) := by
        calc
          _ ≤ prob univ := measure_mono (subset_univ _)
          _ = 1 := measure_univ
      gcongr
    _ = error := one_mul error

/-- Physical freezing at a random number of query steps, for an actual fixed source pool.
Each A_t is a set of histories available at t; the cases must be mutually exclusive. -/
theorem causal_source_probability_random_query_time {Job Bin : Type*} [Fintype Job] [Fintype Bin]
    (keys : Job ⊕ Bin → ℕ) (hinjective : Function.Injective keys) (size : Bin → ℕ)
    (decision : QueryMachine.Decision) (hmeas : ∀ t, Measurable (decision t))
    (cursor : (t : ℕ) → AdaptiveQueries.History t → ℕ) (earliest : ℕ → ℕ)
    (hcausal : CausalRequests decision cursor earliest) (T : ℕ) (hfuture : ∀ i, T < earliest (keys i))
    (event : (t : ℕ) → Set (AdaptiveQueries.History t)) (hevent : ∀ t, MeasurableSet (event t))
    (hpast : ∀ t h, h ∈ event t → PastBefore cursor T t h)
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
  exact causal_frozen_source_probability keys hinjective size decision hmeas cursor earliest hcausal T t
    hfuture (event t) (hevent t) (hpast t) (bad t) (hbad t) error (hsection t)


/-- A monotone actual physical cursor supplies the history-prefix freeze condition. -/
theorem pastBefore_of_monotone_cursor (decision : QueryMachine.Decision)
    (cursor : (t : ℕ) → AdaptiveQueries.History t → ℕ) (sample : AdaptiveQueries.Sample)
    (hmono : Monotone (fun t => cursor t (AdaptiveQueries.history (QueryMachine.policy decision) t sample)))
    (T t : ℕ) (hcurrent : cursor t (AdaptiveQueries.history (QueryMachine.policy decision) t sample) ≤ T) :
    PastBefore cursor T t (AdaptiveQueries.history (QueryMachine.policy decision) t sample) := by
  intro j
  rw [historyPrefix_actual]
  exact (hmono (Nat.le_of_lt j.isLt)).trans hcurrent

end
end TailPacking.SourceFreeze
