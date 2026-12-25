import ProofFormalization.RuntimeRanks

/-! The actual program requests each main-height and endpoint-split business
coordinate at most once. The conclusion is derived from its control flow. -/

namespace TailPacking.ConstructionRuntime

open PackingState Scheduling

noncomputable section

theorem command_mainHeight {state : State} {first : ℕ}
    (hcommand : command state = some (RuntimeKeys.mainHeight first)) :
    state.phase = .height ∧ state.physical.cursor = first := by
  cases hphase : state.phase <;>
    simp only [command, hphase, Option.some.injEq, reduceCtorEq] at hcommand
  · cases hhead : state.quotaQueue.head? with
    | none => simp [hhead] at hcommand
    | some key =>
      have heq : RuntimeKeys.quota key = RuntimeKeys.mainHeight first := by simpa [hhead] using hcommand
      exact False.elim (RuntimeKeys.quota_ne_mainHeight key first heq)
  · exact False.elim (RuntimeKeys.permutation_ne_mainHeight _ _ hcommand)
  · exact ⟨rfl, RuntimeKeys.mainHeight_injective hcommand⟩
  · exact False.elim (RuntimeKeys.mainHeight_ne_endpointSplit _ _ hcommand.symm)

theorem command_endpointSplit {state : State} {first : ℕ}
    (hcommand : command state = some (RuntimeKeys.endpointSplit first)) :
    state.phase = .split ∧ state.physical.cursor = first := by
  cases hphase : state.phase <;>
    simp only [command, hphase, Option.some.injEq, reduceCtorEq] at hcommand
  · cases hhead : state.quotaQueue.head? with
    | none => simp [hhead] at hcommand
    | some key =>
      have heq : RuntimeKeys.quota key = RuntimeKeys.endpointSplit first := by simpa [hhead] using hcommand
      exact False.elim (RuntimeKeys.quota_ne_endpointSplit key first heq)
  · exact False.elim (RuntimeKeys.permutation_ne_endpointSplit _ _ hcommand)
  · exact False.elim (RuntimeKeys.mainHeight_ne_endpointSplit _ _ hcommand)
  · exact ⟨rfl, RuntimeKeys.endpointSplit_injective hcommand⟩

theorem run_after_height_cursor {m horizon time : ℕ} {sample : AdaptiveQueries.Sample}
    (h : (run m horizon time sample).phase = .height) :
    (run m horizon (time + 1) sample).physical.cursor = (run m horizon time sample).physical.cursor := by
  unfold run
  rw [QueryMachine.machineState_succ]
  change (step m horizon (run m horizon time sample) _).physical.cursor = _
  simp only [step, h]
  exact finishHeight_cursor _ _

theorem run_after_split_cursor {m horizon time : ℕ} {sample : AdaptiveQueries.Sample}
    (h : (run m horizon time sample).phase = .split) :
    (run m horizon (time + 1) sample).physical.cursor = (run m horizon time sample).physical.cursor := by
  unfold run
  rw [QueryMachine.machineState_succ]
  change (step m horizon (run m horizon time sample) _).physical.cursor = _
  simp only [step, h]
  exact finishSplit_cursor _ _

theorem mainHeight_not_previously_requested {m horizon time : ℕ} {sample : AdaptiveQueries.Sample}
    (hphase : (run m horizon time sample).phase = .height)
    (previous : ℕ) (hprevious : previous < time) :
    command (run m horizon previous sample) ≠
      some (RuntimeKeys.mainHeight (run m horizon time sample).physical.cursor) := by
  intro hcommand
  have hprev := command_mainHeight hcommand
  have hnext := run_after_height_rank hprev.1
  have heq := (run_after_height_cursor hprev.1).trans hprev.2
  have hrank := run_rank_mono_of_same_cursor m horizon sample (show previous + 1 ≤ time by omega) heq.symm
  rw [hphase] at hrank
  change _ ≤ 4 at hrank
  omega

theorem endpointSplit_not_previously_requested {m horizon time : ℕ} {sample : AdaptiveQueries.Sample}
    (hphase : (run m horizon time sample).phase = .split)
    (previous : ℕ) (hprevious : previous < time) :
    command (run m horizon previous sample) ≠
      some (RuntimeKeys.endpointSplit (run m horizon time sample).physical.cursor) := by
  intro hcommand
  have hprev := command_endpointSplit hcommand
  have hnext := run_after_split_rank hprev.1
  have heq := (run_after_split_cursor hprev.1).trans hprev.2
  have hrank := run_rank_mono_of_same_cursor m horizon sample (show previous + 1 ≤ time by omega) heq.symm
  rw [hphase] at hrank
  change _ ≤ 6 at hrank
  omega

theorem mainHeight_cache_miss {m horizon time : ℕ} {sample : AdaptiveQueries.Sample}
    (hphase : (run m horizon time sample).phase = .height) :
    ¬ QueryMachine.cacheHit
      (AdaptiveQueries.history (QueryMachine.policy (QueryMachine.stateDecision (initial m) command (step m horizon)))
        time sample)
      (QueryMachine.businessKey (RuntimeKeys.mainHeight (run m horizon time sample).physical.cursor)) := by
  rw [QueryMachine.cacheHit_iff_previously_requested]
  rintro ⟨previous, hrequest⟩
  exact mainHeight_not_previously_requested hphase previous previous.isLt hrequest

theorem endpointSplit_cache_miss {m horizon time : ℕ} {sample : AdaptiveQueries.Sample}
    (hphase : (run m horizon time sample).phase = .split) :
    ¬ QueryMachine.cacheHit
      (AdaptiveQueries.history (QueryMachine.policy (QueryMachine.stateDecision (initial m) command (step m horizon)))
        time sample)
      (QueryMachine.businessKey (RuntimeKeys.endpointSplit (run m horizon time sample).physical.cursor)) := by
  rw [QueryMachine.cacheHit_iff_previously_requested]
  rintro ⟨previous, hrequest⟩
  exact endpointSplit_not_previously_requested hphase previous previous.isLt hrequest

end

end TailPacking.ConstructionRuntime
