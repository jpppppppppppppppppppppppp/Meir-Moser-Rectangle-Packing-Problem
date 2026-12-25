import ProofFormalization.RuntimeEndpointData
import ProofFormalization.RuntimePrincipalLedger
import ProofFormalization.QueryMainGroups

/-! Actual main-height queries: predictable members and an unread shared mark. -/
namespace TailPacking.RuntimeMain

open Set MeasureTheory ProbabilityTheory PackingState Scheduling ConstructionRuntime
  ConstructionRuntimeMeasurability PhysicalMeasurability

noncomputable section
set_option maxHeartbeats 800000
attribute [local instance] Classical.propDecidable

abbrev runtimeDecision := RuntimeEndpoints.runtimeDecision

def historyState (origin horizon time : ℕ) : AdaptiveQueries.History time → ConstructionRuntime.State :=
  QueryMachine.foldState (initial origin) command (step origin horizon) time

theorem historyState_actual (origin horizon time : ℕ) (sample : AdaptiveQueries.Sample) :
    historyState origin horizon time
      (AdaptiveQueries.history (runtimePolicy origin horizon) time sample) = run origin horizon time sample := rfl

theorem measurable_historyState (origin horizon time : ℕ) :
    Measurable (historyState origin horizon time) :=
  QueryMachine.measurable_foldState (initial origin) command (step origin horizon)
    measurable_command (measurable_step origin horizon) time

def stateMembers (state : ConstructionRuntime.State) : Finset ℕ :=
  if state.phase = .height then state.selected else ∅

def members (origin horizon : ℕ) : QueryMainGroups.Selection :=
  fun time transcript => stateMembers (historyState origin horizon time transcript)

def reference (origin horizon : ℕ) : QueryMainGroups.Reference :=
  fun time transcript => (historyState origin horizon time transcript).physical.cursor

def heightKey (origin horizon : ℕ) : QueryMainGroups.HeightKey :=
  fun time transcript => RuntimeKeys.mainHeight (historyState origin horizon time transcript).physical.cursor

theorem measurable_stateMembers : Measurable stateMembers :=
  Measurable.ite (measurableSet_eq_fun measurable_runtime_phase measurable_const)
    measurable_runtime_selected measurable_const

theorem measurable_members (origin horizon time : ℕ) : Measurable (members origin horizon time) :=
  measurable_stateMembers.comp (measurable_historyState origin horizon time)

theorem measurable_reference (origin horizon time : ℕ) : Measurable (reference origin horizon time) :=
  (Measurable.of_discrete : Measurable (fun index : ℕ => (index : ℝ))).comp
    ((measurable_physical_cursor.comp measurable_runtime_physical).comp
      (measurable_historyState origin horizon time))

theorem measurable_heightKey (origin horizon time : ℕ) : Measurable (heightKey origin horizon time) :=
  (Measurable.of_discrete : Measurable RuntimeKeys.mainHeight).comp
    ((measurable_physical_cursor.comp measurable_runtime_physical).comp
      (measurable_historyState origin horizon time))

theorem stateMembers_nonempty {state : ConstructionRuntime.State} (h : (stateMembers state).Nonempty) :
    state.phase = .height := by
  by_contra hphase
  simpa only [stateMembers, if_neg hphase, Finset.not_nonempty_empty] using h

theorem firstHeightRequests (origin horizon time : ℕ) :
    QueryMainGroups.FirstHeightRequests (runtimeDecision origin horizon)
      (members origin horizon) (heightKey origin horizon) time := by
  intro index _ sample hnonempty
  change (stateMembers (run origin horizon index sample)).Nonempty at hnonempty
  have hphase := stateMembers_nonempty hnonempty
  constructor
  · change command (run origin horizon index sample) = _
    simp only [command, hphase]
    rfl
  · exact mainHeight_cache_miss hphase

theorem height_reply_eq_nextMark {origin horizon time : ℕ} {sample : AdaptiveQueries.Sample}
    (hphase : (run origin horizon time sample).phase = .height) :
    QueryMachine.actualReply (runtimeDecision origin horizon) time sample =
      some (AdaptiveQueries.nextMark (runtimePolicy origin horizon) time sample) := by
  have hcommand : runtimeDecision origin horizon time
      (AdaptiveQueries.history (runtimePolicy origin horizon) time sample) =
        some (RuntimeKeys.mainHeight (run origin horizon time sample).physical.cursor) := by
    change command (run origin horizon time sample) = _
    simp only [command, hphase]
  have hkey := QueryMachine.cache_miss_reads_business (runtimeDecision origin horizon) time sample _
    hcommand (mainHeight_cache_miss hphase)
  rw [QueryMachine.actualReply_query _ _ _ _ hcommand]
  congr 1
  change sample _ = sample _
  exact congrArg sample hkey.symm

theorem run_after_height {origin horizon time : ℕ} {sample : AdaptiveQueries.Sample}
    (hphase : (run origin horizon time sample).phase = .height) :
    run origin horizon (time + 1) sample = finishHeight (run origin horizon time sample)
      (AdaptiveQueries.nextMark (runtimePolicy origin horizon) time sample) := by
  have hstep := QueryMachine.machineState_succ (initial origin) command (step origin horizon) time sample
  change run origin horizon (time + 1) sample = step origin horizon (run origin horizon time sample)
    (QueryMachine.actualReply (runtimeDecision origin horizon) time sample) at hstep
  rw [hstep, step, hphase, height_reply_eq_nextMark hphase]
  rfl

theorem requestedGroupLoad_eq_actual (origin horizon N time : ℕ) (sample : AdaptiveQueries.Sample) :
    QueryMainGroups.requestedGroupLoad (runtimeDecision origin horizon) (members origin horizon)
      (reference origin horizon) (heightKey origin horizon) N time sample =
      MainGroups.groupLoad N (stateMembers (run origin horizon time sample))
        ((run origin horizon time sample).physical.cursor : ℝ)
        (AdaptiveQueries.nextMark (runtimePolicy origin horizon) time sample) := by
  exact QueryMainGroups.requestedGroupLoad_eq_nextMark _ _ _ _ (time + 1)
    (firstHeightRequests origin horizon (time + 1)) N time (Nat.lt_succ_self _) sample

theorem checked_height_load {origin horizon time : ℕ} {sample : AdaptiveQueries.Sample}
    (hphase : (run origin horizon time sample).phase = .height)
    (row : RowOperation.PrescribedRow)
    (hrow : CheckedRows.checkRow
      ((run origin horizon time sample).physical.geometry.rectangles .primary).shortSide
      (MainRows.markedHeight ((run origin horizon time sample).physical.cursor : ℝ)
        (heightMark (run origin horizon time sample).physical.cursor
          (AdaptiveQueries.nextMark (runtimePolicy origin horizon) time sample)))
      (run origin horizon time sample).selected = some row)
    (hmark : AdaptiveQueries.nextMark (runtimePolicy origin horizon) time sample ∈ Ico (0 : ℝ) 1)
    (N : ℕ) :
    (PrincipalLedger.rowEntry row none).load N =
      QueryMainGroups.requestedGroupLoad (runtimeDecision origin horizon) (members origin horizon)
        (reference origin horizon) (heightKey origin horizon) N time sample := by
  rw [requestedGroupLoad_eq_actual]
  simp only [stateMembers, hphase, ↓reduceIte]
  exact PrincipalLedger.checked_main_row_load_of_mem _ _ _ hmark _ row hrow N

end
end TailPacking.RuntimeMain
