import ProofFormalization.ConstructionRuntime

/-! Basic control-flow facts about the actual program, before probabilistic
or geometric success is asserted. -/

namespace TailPacking.ConstructionRuntime

open Set PackingState Scheduling

noncomputable section

theorem finishQuotas_cursor (m : ℕ) (state : State) :
    (finishQuotas m state).physical.cursor = state.physical.cursor := by
  unfold finishQuotas
  split
  · rfl
  · split_ifs <;> rfl

theorem finishPermutation_cursor (m : ℕ) (state : State) (mark : ℝ) :
    (finishPermutation m state mark).physical.cursor = state.physical.cursor := by
  unfold finishPermutation
  split <;> rfl

theorem checkLoads_cursor (state : State) : (checkLoads state).physical.cursor = state.physical.cursor := by
  unfold checkLoads
  split_ifs <;> rfl

theorem checkAllocation_cursor (m : ℕ) (state : State) (key : PieceId) :
    (checkAllocation m state key).physical.cursor = state.physical.cursor := by
  unfold checkAllocation
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem chooseMain_cursor (m : ℕ) (state : State) :
    (chooseMain m state).physical.cursor = state.physical.cursor := by
  unfold chooseMain
  dsimp only
  split
  · rfl
  · split_ifs <;> rfl

theorem chooseInherited_cursor (state : State) (key : PieceId) :
    (chooseInherited state key).physical.cursor = state.physical.cursor := by
  unfold chooseInherited
  split
  · rfl
  · dsimp only
    split <;> rfl

theorem selectRow_cursor (m : ℕ) (state : State) :
    (selectRow m state).physical.cursor = state.physical.cursor := by
  unfold selectRow
  split_ifs
  · rfl
  · split
    · rfl
    · exact chooseMain_cursor m state
    · exact chooseInherited_cursor state _

theorem finishHeight_cursor (state : State) (mark : ℝ) :
    (finishHeight state mark).physical.cursor = state.physical.cursor := by
  unfold finishHeight
  dsimp only
  split <;> rfl

theorem prepareSplit_cursor (state : State) :
    (prepareSplit state).physical.cursor = state.physical.cursor := by
  unfold prepareSplit
  split
  · rfl
  · split_ifs <;> rfl

theorem finishSplit_cursor (state : State) (mark : ℝ) :
    (finishSplit state mark).physical.cursor = state.physical.cursor := by
  cases hrow : state.row with
  | none => simp [finishSplit, hrow, fail]
  | some row =>
    cases hparent : state.parent with
    | some key => simp [finishSplit, hrow, hparent, Physical.State.commitInherited]
    | none =>
      by_cases hfit : row.H ≤ (state.physical.geometry.rectangles .primary).longSide
      all_goals simp [finishSplit, hrow, hparent, hfit, Physical.State.commitMain, fail]

/-- A query-machine step changes the physical cursor by at most one.
All quota, permutation, height and split queries leave it unchanged. -/
theorem step_cursor (m horizon : ℕ) (state : State) (reply : QueryMachine.Reply) :
    state.physical.cursor ≤ (step m horizon state reply).physical.cursor ∧
      (step m horizon state reply).physical.cursor ≤ state.physical.cursor + 1 := by
  cases hphase : state.phase <;> simp only [step, hphase]
  · split_ifs <;> simp
  · split <;> simp [prepareQuota]
  · split
    · rw [finishQuotas_cursor]
      omega
    · simp
  · rw [finishPermutation_cursor]
    omega
  · rw [checkLoads_cursor]
    omega
  · split
    · simp
    · rw [checkAllocation_cursor]
      simp
  · rw [selectRow_cursor]
    omega
  · rw [finishHeight_cursor]
    omega
  · rw [prepareSplit_cursor]
    omega
  · rw [finishSplit_cursor]
    omega
  · split_ifs <;> simp [Physical.State.advance, fail]
  · omega
  · omega

theorem run_cursor_step (m horizon time : ℕ) (sample : AdaptiveQueries.Sample) :
    (run m horizon time sample).physical.cursor ≤ (run m horizon (time + 1) sample).physical.cursor ∧
      (run m horizon (time + 1) sample).physical.cursor ≤ (run m horizon time sample).physical.cursor + 1 := by
  unfold run
  rw [QueryMachine.machineState_succ]
  exact step_cursor m horizon _ _

theorem run_cursor_mono (m horizon : ℕ) (sample : AdaptiveQueries.Sample) :
    Monotone (fun time => (run m horizon time sample).physical.cursor) :=
  monotone_nat_of_le_succ (fun time => (run_cursor_step m horizon time sample).1)

theorem run_cursor_bounds (m horizon time : ℕ) (sample : AdaptiveQueries.Sample) :
    m ≤ (run m horizon time sample).physical.cursor ∧
      (run m horizon time sample).physical.cursor ≤ m + time := by
  induction time with
  | zero => simp [run_zero, initial, Physical.State.initial]
  | succ time ih =>
    have h := run_cursor_step m horizon time sample
    constructor <;> omega

theorem command_success (state : State) (h : state.phase = .success) : command state = none := by
  simp [command, h]

theorem command_failure (state : State) (reason : Failure) (h : state.phase = .failure reason) :
    command state = none := by
  simp [command, h]

theorem run_terminal_stable {m horizon time : ℕ} {sample : AdaptiveQueries.Sample}
    (h : (run m horizon time sample).phase = .success ∨
      ∃ reason, (run m horizon time sample).phase = .failure reason) (later : ℕ) :
    run m horizon (time + later) sample = run m horizon time sample := by
  induction later with
  | zero => simp
  | succ later ih =>
    rw [Nat.add_succ]
    unfold run at ih ⊢
    rw [QueryMachine.machineState_succ, ih]
    exact terminal_step m horizon _ _ h

end

end TailPacking.ConstructionRuntime
