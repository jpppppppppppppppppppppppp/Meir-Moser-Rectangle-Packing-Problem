import ProofFormalization.RuntimeCache
import Mathlib.Order.WellFounded

namespace TailPacking.ConstructionRuntime

open Set PackingState Scheduling

noncomputable section
set_option maxHeartbeats 800000
attribute [local instance] Classical.propDecidable

/-- Termination includes both successful completion and a recorded failure. -/
def Terminal (state : State) : Prop := state.phase = .success ∨ ∃ reason, state.phase = .failure reason

/-- Only preparation and terminal phases may lie beyond the finite physical horizon. -/
def InsideHorizon (horizon : ℕ) (state : State) : Prop :=
  state.physical.cursor ≤ horizon ∨ state.phase = .prepare ∨ Terminal state

theorem step_cursor_eq_of_not_advance (m horizon : ℕ) (state : State) (reply : QueryMachine.Reply)
    (hne : state.phase ≠ .advance) :
    (step m horizon state reply).physical.cursor = state.physical.cursor := by
  cases hphase : state.phase <;> simp only [step, hphase]
  · split <;> rfl
  · split <;> rfl
  · split
    · exact finishQuotas_cursor _ _
    · rfl
  · exact finishPermutation_cursor _ _ _
  · exact checkLoads_cursor _
  · split
    · rfl
    · exact checkAllocation_cursor _ _ _
  · exact selectRow_cursor _ _
  · exact finishHeight_cursor _ _
  · exact prepareSplit_cursor _
  · exact finishSplit_cursor _ _
  · exact False.elim (hne hphase)

theorem step_insideHorizon (m horizon : ℕ) (state : State) (reply : QueryMachine.Reply)
    (h : InsideHorizon horizon state) : InsideHorizon horizon (step m horizon state reply) := by
  by_cases ht : Terminal state
  · rw [terminal_step m horizon state reply ht]
    exact h
  by_cases hp : state.phase = .prepare
  · simp only [step, hp]
    split_ifs with hh
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl (Nat.le_of_not_gt hh)
  by_cases ha : state.phase = .advance
  · simp only [step, ha]
    split_ifs
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
  · apply Or.inl
    rw [step_cursor_eq_of_not_advance m horizon state reply ha]
    exact h.resolve_right (fun h => h.elim hp ht)

theorem run_insideHorizon (m horizon time : ℕ) (sample : AdaptiveQueries.Sample) :
    InsideHorizon horizon (run m horizon time sample) := by
  induction time with
  | zero => exact Or.inr (Or.inl rfl)
  | succ time ih =>
      unfold run
      rw [QueryMachine.machineState_succ]
      exact step_insideHorizon m horizon _ _ ih

/-- Earlier components may reset later counters. All components remain natural numbers. -/
def controlBlock : Phase → ℕ
  | .prepare => 5
  | .revealNext | .quota | .permutation => 4
  | .checkLoads => 3
  | .allocations => 2
  | .selectRow | .height | .prepareSplit | .split | .advance => 1
  | .success | .failure _ => 0

def controlStage : Phase → ℕ
  | .revealNext => 3
  | .quota => 2
  | .permutation => 1
  | .selectRow => 5
  | .height => 4
  | .prepareSplit => 3
  | .split => 2
  | .advance => 1
  | _ => 0

def controlQueue (state : State) : ℕ :=
  match state.phase with
  | .quota => state.quotaQueue.length
  | .allocations => state.allocationQueue.length
  | _ => 0

abbrev Progress := ℕ × ℕ × ℕ × ℕ × ℕ

def progressRel : Progress → Progress → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))))

def progress (m horizon : ℕ) (state : State) : Progress :=
  (horizon + 1 - state.physical.cursor, controlBlock state.phase,
    (RevealSchedule.dueBins m state.physical.cursor \ state.cached).card,
    controlStage state.phase, controlQueue state)

theorem progressRel_wellFounded : WellFounded progressRel :=
  Nat.lt_wfRel.wf.prod_lex (Nat.lt_wfRel.wf.prod_lex
    (Nat.lt_wfRel.wf.prod_lex (Nat.lt_wfRel.wf.prod_lex Nat.lt_wfRel.wf)))

theorem caching_due_decreases {m cursor bin : ℕ} {cached : Finset ℕ}
    (hdue : bin ∈ RevealSchedule.dueBins m cursor) (hnew : bin ∉ cached) :
    (RevealSchedule.dueBins m cursor \ insert bin cached).card <
      (RevealSchedule.dueBins m cursor \ cached).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro i hi
    have hh := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨hh.1, fun hc => hh.2 (Finset.mem_insert_of_mem hc)⟩
  · intro heq
    have hb : bin ∈ RevealSchedule.dueBins m cursor \ cached := Finset.mem_sdiff.mpr ⟨hdue, hnew⟩
    rw [← heq] at hb
    exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_insert_self _ _)

/-- Every nonterminal reachable step strictly decreases the lexicographic progress measure. -/
theorem step_progress {m : ℕ} (hm : 1 ≤ m) (horizon : ℕ) (state : State) (reply : QueryMachine.Reply)
    (hinside : InsideHorizon horizon state) (hwork : BinWork m state) (huncached : UncachedBin state)
    (hactive : ¬ Terminal state) :
    progressRel (progress m horizon (step m horizon state reply)) (progress m horizon state) := by
  have hcaching : state.phase = .quota ∨ state.phase = .permutation →
      (RevealSchedule.dueBins m state.physical.cursor \ insert state.currentBin state.cached).card <
        (RevealSchedule.dueBins m state.physical.cursor \ state.cached).card := by
    intro hp
    exact caching_due_decreases ((RevealSchedule.mem_dueBins hm).mpr (hwork hp).1) (huncached hp)
  cases hphase : state.phase <;> simp only [step, hphase]
  all_goals try have hcache := hcaching (Or.inl hphase)
  all_goals try have hcache := hcaching (Or.inr hphase)
  all_goals try simp only [finishQuotas, cacheBad, finishPermutation, checkLoads, checkAllocation,
    chooseMain, chooseInherited, selectRow, finishHeight, prepareSplit, finishSplit, prepareQuota, fail]
  all_goals repeat' split
  all_goals simp only [progressRel, progress, controlBlock, controlStage, controlQueue, hphase,
    Physical.State.advance, Physical.State.commitLabels, Physical.State.commitAssignment,
    Prod.lex_def]
  all_goals simp_all [InsideHorizon, Terminal]
  all_goals try omega
  all_goals cases hparent : state.parent <;> simp_all [Physical.State.commitInherited]
  all_goals aesop (add simp [Physical.State.commitMain])

/-- The actual finite-horizon query program reaches success or a recorded failure
on every sample, without a geometric-success assumption or a uniform fuel bound. -/
theorem run_terminates {m : ℕ} (hm : 1 ≤ m) (horizon : ℕ) (sample : AdaptiveQueries.Sample) :
    ∃ time : ℕ, Terminal (run m horizon time sample) := by
  by_contra hnone
  have hactive : ∀ time, ¬ Terminal (run m horizon time sample) := by simpa only [not_exists] using hnone
  obtain ⟨rank, ⟨time, htime⟩, hminimal⟩ := progressRel_wellFounded.has_min
    (Set.range (fun time => progress m horizon (run m horizon time sample))) ⟨_, ⟨0, rfl⟩⟩
  have hstep := step_progress hm horizon (run m horizon time sample)
    (QueryMachine.actualReply (QueryMachine.stateDecision (initial m) command (step m horizon)) time sample)
    (run_insideHorizon m horizon time sample) (run_binWork hm horizon time sample)
    (run_uncachedBin m horizon time sample) (hactive time)
  have hrun : run m horizon (time + 1) sample = step m horizon (run m horizon time sample)
      (QueryMachine.actualReply (QueryMachine.stateDecision (initial m) command (step m horizon)) time sample) :=
    QueryMachine.machineState_succ _ _ _ _ _
  dsimp only at htime
  rw [← hrun, htime] at hstep
  exact hminimal _ ⟨time + 1, rfl⟩ hstep

/-- Once the terminal state is reached, all later query-machine steps preserve it. -/
theorem run_eventually_constant_terminal {m : ℕ} (hm : 1 ≤ m) (horizon : ℕ)
    (sample : AdaptiveQueries.Sample) :
    ∃ time : ℕ, Terminal (run m horizon time sample) ∧
      ∀ later : ℕ, run m horizon (time + later) sample = run m horizon time sample := by
  obtain ⟨time, ht⟩ := run_terminates hm horizon sample
  exact ⟨time, ht, run_terminal_stable ht⟩

end
end TailPacking.ConstructionRuntime
