import ProofFormalization.RuntimeEndpointLedger
import ProofFormalization.RuntimeInvariant

/-! The real cut counter and persistent endpoint ledger are exact finite query sums. -/
namespace TailPacking.RuntimeEndpoints

open Set MeasureTheory ProbabilityTheory PackingState Scheduling ConstructionRuntime RuntimeGeometry

noncomputable section
set_option maxHeartbeats 800000

def heightAt (origin horizon time : ℕ) (sample : AdaptiveQueries.Sample) : ℝ :=
  (rowParameters (run origin horizon time sample)).1

def endpointAt (origin horizon time : ℕ) (sample : AdaptiveQueries.Sample) : ℝ :=
  (rowParameters (run origin horizon time sample)).2

def actualLoadAt (origin horizon N time : ℕ) (sample : AdaptiveQueries.Sample) : ℝ :=
  Endpoints.endpointLoad N (heightAt origin horizon time sample) (endpointAt origin horizon time sample)
    (splitMark ((QueryMachine.actualReply (runtimeDecision origin horizon) time sample).getD 0))

def freshLoadAt (origin horizon N time : ℕ) (sample : AdaptiveQueries.Sample) : ℝ :=
  Endpoints.endpointLoad N (heightAt origin horizon time sample) (endpointAt origin horizon time sample)
    (nextSplitMark origin horizon time sample)

theorem heightAt_predictable (origin horizon time : ℕ) :
    Measurable[queryFiltration origin horizon time] (heightAt origin horizon time) :=
  (measurable_rowParameters.comp (run_predictable origin horizon time)).fst

theorem endpointAt_predictable (origin horizon time : ℕ) :
    Measurable[queryFiltration origin horizon time] (endpointAt origin horizon time) :=
  (measurable_rowParameters.comp (run_predictable origin horizon time)).snd

theorem actualLoadAt_eq_freshLoadAt_ae (origin horizon N time : ℕ) :
    actualLoadAt origin horizon N time =ᵐ[AdaptiveQueries.sampleLaw] freshLoadAt origin horizon N time := by
  filter_upwards [nextMark_ae_mem origin horizon time] with sample hmark
  by_cases hphase : (run origin horizon time sample).phase = .split
  · unfold actualLoadAt freshLoadAt nextSplitMark
    rw [split_reply_eq_nextMark hphase, Option.getD_some, splitMark_eq_cutMark hmark]
  · unfold actualLoadAt freshLoadAt heightAt endpointAt
    rw [rowParameters_other hphase]
    simp only [endpointLoad_zero_height]

theorem run_cutHeight_sum {origin : ℕ} {a : ℝ} (horizon : ℕ) (sample : AdaptiveQueries.Sample)
    (hinvariant : ∀ time, Nonempty (Invariant origin a (run origin horizon time sample))) (time : ℕ) :
    (run origin horizon time sample).cutHeight = ∑ j ∈ Finset.range time, heightAt origin horizon j sample := by
  induction time with
  | zero => simp [run_zero, initial]
  | succ time ih =>
    obtain ⟨invariant⟩ := hinvariant time
    have h := step_cutHeight horizon (run origin horizon time sample) invariant.readiness
      (QueryMachine.actualReply (runtimeDecision origin horizon) time sample)
    have hr : run origin horizon (time + 1) sample =
        step origin horizon (run origin horizon time sample)
          (QueryMachine.actualReply (runtimeDecision origin horizon) time sample) :=
      QueryMachine.machineState_succ _ _ _ _ _
    rw [← hr] at h
    rw [h, Finset.sum_range_succ, ih]
    rfl

theorem run_endpointLoad_sum {origin : ℕ} {a : ℝ} (horizon : ℕ) (sample : AdaptiveQueries.Sample)
    (hthreshold : AutomaticJobCreation.threshold ≤ origin)
    (hinvariant : ∀ time, Nonempty (Invariant origin a (run origin horizon time sample)))
    (N time : ℕ) :
    (run origin horizon time sample).physical.registry.endpointLoad N =
      ∑ j ∈ Finset.range time, actualLoadAt origin horizon N j sample := by
  induction time with
  | zero => simp [run_zero, initial, Physical.State.initial, Registry.empty, Registry.endpointLoad]
  | succ time ih =>
    obtain ⟨invariant⟩ := hinvariant time
    have h := step_endpointLoad horizon (run origin horizon time sample) invariant.certificate.core
      (hthreshold.trans invariant.certificate.core.cursor_lower) invariant.readiness
      (QueryMachine.actualReply (runtimeDecision origin horizon) time sample) N
    have hr : run origin horizon (time + 1) sample =
        step origin horizon (run origin horizon time sample)
          (QueryMachine.actualReply (runtimeDecision origin horizon) time sample) :=
      QueryMachine.machineState_succ _ _ _ _ _
    rw [← hr] at h
    rw [h, Finset.sum_range_succ, ih]
    rfl

theorem parameters_geometry {origin : ℕ} {a : ℝ} {state : ConstructionRuntime.State}
    (invariant : Invariant origin a state)
    (hN : AutomaticJobCreation.threshold ≤ state.physical.cursor) :
    0 ≤ (rowParameters state).1 ∧ 0 < (rowParameters state).2 ∧
      (1 / 8 : ℝ) * (rowParameters state).1 ^ (5 / 4 : ℝ) ≤ (rowParameters state).2 := by
  refine ⟨(rowParameters_nonneg state).1, (rowParameters_nonneg state).2, ?_⟩
  by_cases hphase : state.phase = .split
  · obtain ⟨row, hrow, ready⟩ := invariant.readiness.cut (Or.inr hphase)
    rw [rowParameters_split hphase hrow]
    exact (ready_endpoint_bounds invariant.certificate.core hN ready).1
  · rw [rowParameters_other hphase]
    norm_num

/-- No cumulative endpoint budget is assumed. The actual certified forest supplies it. -/
theorem eventually_endpoint_run_data (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ origin₀ : ℕ, 1 ≤ origin₀ ∧ ∀ origin ≥ origin₀, ∀ horizon time sample,
      (∑ j ∈ Finset.range time, heightAt origin horizon j sample) ≤ Reservoir.endpointBudget / 2 ∧
      (∀ j, 0 ≤ heightAt origin horizon j sample ∧ 0 < endpointAt origin horizon j sample ∧
        (1 / 8 : ℝ) * (heightAt origin horizon j sample) ^ (5 / 4 : ℝ) ≤ endpointAt origin horizon j sample) ∧
      ∀ N, (run origin horizon time sample).physical.registry.endpointLoad N =
        ∑ j ∈ Finset.range time, actualLoadAt origin horizon N j sample := by
  obtain ⟨first, hfirst, hinvariants⟩ := eventually_run_invariant a ha haUpper
  obtain ⟨second, hsecond, hbudgets⟩ := eventually_raw_budgets a ha
  refine ⟨max first (max second AutomaticJobCreation.threshold), hfirst.trans (le_max_left _ _), ?_⟩
  intro origin horigin horizon time sample
  have hf : first ≤ origin := (le_max_left _ _).trans horigin
  have hs : second ≤ origin := (le_max_left _ _).trans ((le_max_right _ _).trans horigin)
  have ht : AutomaticJobCreation.threshold ≤ origin := (le_max_right _ _).trans ((le_max_right _ _).trans horigin)
  have hi : ∀ time, Nonempty (Invariant origin a (run origin horizon time sample)) :=
    fun time => hinvariants origin hf horizon time sample
  obtain ⟨invariant⟩ := hi time
  refine ⟨?_, ?_, fun N => run_endpointLoad_sum horizon sample ht hi N time⟩
  · rw [← run_cutHeight_sum horizon sample hi time]
    exact (hbudgets origin hs _ invariant.certificate).1.le
  · intro j
    obtain ⟨invariant⟩ := hi j
    exact parameters_geometry invariant (ht.trans invariant.certificate.core.cursor_lower)

end
end TailPacking.RuntimeEndpoints
