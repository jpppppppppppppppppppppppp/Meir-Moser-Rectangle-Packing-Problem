import ProofFormalization.RuntimeControl

/-! Phase ranks separate fresh main-height and endpoint-split requests at
one physical index. Bin-query loops precede either of these requests. -/

namespace TailPacking.ConstructionRuntime

open PackingState Scheduling

noncomputable section

def phaseRank : Phase → ℕ
  | .prepare | .revealNext | .quota | .permutation => 0
  | .checkLoads => 1
  | .allocations => 2
  | .selectRow => 3
  | .height => 4
  | .prepareSplit => 5
  | .split => 6
  | .advance => 7
  | .success | .failure _ => 8

theorem phaseRank_le (phase : Phase) : phaseRank phase ≤ 8 := by
  cases phase <;> norm_num [phaseRank, fail]

theorem checkLoads_rank (state : State) : 2 ≤ phaseRank (checkLoads state).phase := by
  unfold checkLoads
  split_ifs <;> norm_num [phaseRank, fail]

theorem checkAllocation_rank (m : ℕ) (state : State) (key : PieceId) :
    phaseRank state.phase ≤ phaseRank (checkAllocation m state key).phase := by
  unfold checkAllocation
  dsimp only
  split
  · exact le_rfl
  · split
    · exact phaseRank_le _
    · split <;> first | exact le_rfl | exact phaseRank_le _

theorem chooseMain_rank (m : ℕ) (state : State) : 4 ≤ phaseRank (chooseMain m state).phase := by
  unfold chooseMain
  dsimp only
  split
  · norm_num [phaseRank, fail]
  · split_ifs <;> norm_num [phaseRank, fail]

theorem chooseInherited_rank (state : State) (key : PieceId) :
    5 ≤ phaseRank (chooseInherited state key).phase := by
  unfold chooseInherited
  split
  · norm_num [phaseRank, fail]
  · dsimp only
    split <;> norm_num [phaseRank, fail]

theorem selectRow_rank (m : ℕ) (state : State) : 4 ≤ phaseRank (selectRow m state).phase := by
  unfold selectRow
  split
  · norm_num [phaseRank, fail]
  · split
    · norm_num [phaseRank, fail]
    · exact chooseMain_rank m state
    · exact le_trans (by norm_num [phaseRank]) (chooseInherited_rank state _)

theorem finishHeight_rank (state : State) (mark : ℝ) :
    5 ≤ phaseRank (finishHeight state mark).phase := by
  unfold finishHeight
  dsimp only
  split <;> norm_num [phaseRank, fail]

theorem prepareSplit_rank (state : State) : 6 ≤ phaseRank (prepareSplit state).phase := by
  unfold prepareSplit
  split
  · norm_num [phaseRank, fail]
  · split_ifs <;> norm_num [phaseRank, fail]

theorem finishSplit_rank (state : State) (mark : ℝ) :
    7 ≤ phaseRank (finishSplit state mark).phase := by
  unfold finishSplit
  dsimp only
  split
  · norm_num [phaseRank, fail]
  · split <;> norm_num [phaseRank, fail]

/-- A phase cannot move backwards while the physical index stays fixed. -/
theorem step_rank_of_same_cursor (m horizon : ℕ) (state : State) (reply : QueryMachine.Reply)
    (hsame : (step m horizon state reply).physical.cursor = state.physical.cursor) :
    phaseRank state.phase ≤ phaseRank (step m horizon state reply).phase := by
  cases hphase : state.phase <;> simp only [step, hphase]
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact le_trans (by norm_num [phaseRank]) (checkLoads_rank state)
  · cases hqueue : state.allocationQueue with
    | nil => norm_num [phaseRank]
    | cons key rest =>
      have h := checkAllocation_rank m { state with allocationQueue := rest } key
      simpa only [hphase] using h
  · exact le_trans (by norm_num [phaseRank]) (selectRow_rank m state)
  · exact le_trans (by norm_num [phaseRank]) (finishHeight_rank state _)
  · exact le_trans (by norm_num [phaseRank]) (prepareSplit_rank state)
  · exact le_trans (by norm_num [phaseRank]) (finishSplit_rank state _)
  · simp only [step, hphase] at hsame
    split_ifs at hsame ⊢ with htile
    · change state.physical.cursor + 1 = state.physical.cursor at hsame
      omega
    · norm_num [phaseRank, fail]
  · exact le_rfl
  · exact le_rfl

theorem run_rank_mono_of_same_cursor (m horizon : ℕ) (sample : AdaptiveQueries.Sample)
    {first last : ℕ} (horder : first ≤ last)
    (hsame : (run m horizon last sample).physical.cursor = (run m horizon first sample).physical.cursor) :
    phaseRank (run m horizon first sample).phase ≤ phaseRank (run m horizon last sample).phase := by
  induction last, horder using Nat.le_induction with
  | base => exact le_rfl
  | @succ last horder ih =>
    have hbefore := run_cursor_mono m horizon sample horder
    have hafter := (run_cursor_step m horizon last sample).1
    dsimp only at hbefore
    have hmid : (run m horizon last sample).physical.cursor =
        (run m horizon first sample).physical.cursor := by omega
    have heq : (run m horizon (last + 1) sample).physical.cursor =
        (run m horizon last sample).physical.cursor := by omega
    have hstep := step_rank_of_same_cursor m horizon (run m horizon last sample)
      (QueryMachine.actualReply (QueryMachine.stateDecision (initial m) command (step m horizon)) last sample)
    have hr : run m horizon (last + 1) sample = step m horizon (run m horizon last sample)
        (QueryMachine.actualReply (QueryMachine.stateDecision (initial m) command (step m horizon)) last sample) :=
      QueryMachine.machineState_succ _ _ _ _ _
    rw [hr] at heq ⊢
    exact (ih hmid).trans (hstep heq)

theorem run_after_height_rank {m horizon time : ℕ} {sample : AdaptiveQueries.Sample}
    (h : (run m horizon time sample).phase = .height) :
    5 ≤ phaseRank (run m horizon (time + 1) sample).phase := by
  unfold run
  rw [QueryMachine.machineState_succ]
  change 5 ≤ phaseRank (step m horizon (run m horizon time sample) _).phase
  simp only [step, h]
  exact finishHeight_rank _ _

theorem run_after_split_rank {m horizon time : ℕ} {sample : AdaptiveQueries.Sample}
    (h : (run m horizon time sample).phase = .split) :
    7 ≤ phaseRank (run m horizon (time + 1) sample).phase := by
  unfold run
  rw [QueryMachine.machineState_succ]
  change 7 ≤ phaseRank (step m horizon (run m horizon time sample) _).phase
  simp only [step, h]
  exact finishSplit_rank _ _

end

end TailPacking.ConstructionRuntime
