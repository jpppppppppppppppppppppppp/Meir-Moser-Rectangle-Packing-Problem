import ProofFormalization.RuntimeKeys
import ProofFormalization.BinRevelation
import ProofFormalization.MainSelectionMeasurability

/-!
# The total finite-horizon construction program

This file defines the actual program, including failed outcomes. Its state
contains ordinary data and no assertion that the construction succeeds.
Random requests are interpreted by QueryMachine, which caches business keys.
Deterministic transitions have no business request. All real inputs are
interpreted through fractional parts, agreeing with the supplied uniform marks
on [0,1). A cached bad bin does not stop physical processing until use.
-/

namespace TailPacking.ConstructionRuntime

open Set PackingState Scheduling

noncomputable section

inductive Failure where
  | principalLoad (index : ℕ)
  | endpointLoad (index : ℕ)
  | binOccupancy (bin : ℕ)
  | binInput (bin index : ℕ)
  | unavailableBin (bin : ℕ)
  | allocation (key : PieceId)
  | rowGeometry
  | heightBudget
  | boundaryBudget
  | unplacedIndex
  | unavailableLabel
  deriving DecidableEq

inductive Phase where
  | prepare
  | revealNext
  | quota
  | permutation
  | checkLoads
  | allocations
  | selectRow
  | height
  | prepareSplit
  | split
  | advance
  | success
  | failure (reason : Failure)
  deriving DecidableEq

structure BinSnapshot where
  registry : Registry
  marks : PieceId → ℝ
  permutationMark : ℝ

structure State where
  physical : Physical.State
  phase : Phase
  cached : Finset ℕ
  bad : ℕ → Option Failure
  snapshots : ℕ → Option BinSnapshot
  currentBin : ℕ
  poolRegistry : Registry
  quotaQueue : List PieceId
  quotaMarks : PieceId → ℝ
  allocationQueue : List PieceId
  selected : Finset ℕ
  selectedNext : ℕ
  row : Option RowOperation.PrescribedRow
  parent : Option PieceId
  cutHeight : ℝ
  endpointBoundary : ℝ

def initial (m : ℕ) : State :=
  ⟨Physical.State.initial m, .prepare, ∅, fun _ => none, fun _ => none, 0, Registry.empty m,
    [], fun _ => 0, [], ∅, m, none, none, 0, 0⟩

def unitMark (mark : ℝ) : ℝ := Int.fract mark
def splitMark (mark : ℝ) : ℝ := 1 / 3 + unitMark mark / 15
def heightMark (first : ℕ) (mark : ℝ) : ℝ :=
  1 + MainRows.heightMargin (first : ℝ) +
    (1 / 10 - 2 * MainRows.heightMargin (first : ℝ)) * unitMark mark

theorem unitMark_mem (mark : ℝ) : unitMark mark ∈ Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg mark, Int.fract_lt_one mark⟩

theorem unitMark_eq_of_mem {mark : ℝ} (h : mark ∈ Ico (0 : ℝ) 1) : unitMark mark = mark :=
  Int.fract_eq_self.mpr h

theorem splitMark_bounds (mark : ℝ) : (1 / 3 : ℝ) ≤ splitMark mark ∧ splitMark mark ≤ (2 / 5 : ℝ) := by
  have h := unitMark_mem mark
  unfold splitMark
  constructor <;> linarith [h.1, h.2]

def fail (state : State) (reason : Failure) : State := { state with phase := .failure reason }

/-- Read a mark only in the three random phases. Group membership and the
cut-budget checks have already been stored when these requests are issued. -/
def command (state : State) : QueryMachine.Command :=
  match state.phase with
  | .quota => state.quotaQueue.head?.map RuntimeKeys.quota
  | .permutation => some (RuntimeKeys.permutation state.currentBin)
  | .height => some (RuntimeKeys.mainHeight state.physical.cursor)
  | .split => some (RuntimeKeys.endpointSplit state.physical.cursor)
  | _ => none

def inputFailure (registry : Registry) (m bin : ℕ) : Option Failure := by
  classical
  let badIndices := (LabelLedger.indices m bin).filter (fun i =>
    ¬ (registry.principalLoad i ≤ (85 / 100 : ℝ) ∧ registry.endpointLoad i ≤ (1 / 100 : ℝ)))
  exact if h : badIndices.Nonempty then some (.binInput bin (badIndices.min' h)) else none

def cacheBad (state : State) (reason : Failure) : State :=
  { state with
    phase := .revealNext
    cached := insert state.currentBin state.cached
    bad := Function.update state.bad state.currentBin (some reason) }

def requiredBinFailure (state : State) (bins : Finset ℕ) : Option Failure := by
  classical
  let badBins := bins.filter (fun b => b ∉ state.cached ∨ (state.bad b).isSome)
  exact if h : badBins.Nonempty then
    let b := badBins.min' h
    some ((state.bad b).getD (.unavailableBin b)) else none

def prepareQuota (m : ℕ) (state : State) (bin : ℕ) : State :=
  { state with
    phase := .quota
    currentBin := bin
    poolRegistry := state.physical.registry
    quotaQueue := (BinRevelation.pool state.physical.registry m bin).toList
    quotaMarks := fun _ => 0 }

def finishQuotas (m : ℕ) (state : State) : State := by
  classical
  exact match inputFailure state.poolRegistry m state.currentBin with
  | some reason => cacheBad state reason
  | none => if BinRevelation.Good state.poolRegistry m state.currentBin state.quotaMarks then
      { state with phase := .permutation }
    else cacheBad state (.binOccupancy state.currentBin)

def finishPermutation (m : ℕ) (state : State) (mark : ℝ) : State :=
  match BinRevelation.evaluate state.poolRegistry m state.currentBin state.quotaMarks (unitMark mark) with
  | none => cacheBad state (.binOccupancy state.currentBin)
  | some labels =>
    { state with
      phase := .revealNext
      physical := state.physical.commitLabels (LabelLedger.reveal state.physical.labels m state.currentBin labels),
      cached := insert state.currentBin state.cached,
      bad := Function.update state.bad state.currentBin none,
      snapshots := Function.update state.snapshots state.currentBin
        (some ⟨state.poolRegistry, state.quotaMarks, unitMark mark⟩) }

def checkLoads (state : State) : State := by
  classical
  exact if state.physical.registry.principalLoad state.physical.cursor > (85 / 100 : ℝ) then
      fail state (.principalLoad state.physical.cursor)
    else if state.physical.registry.endpointLoad state.physical.cursor > (1 / 100 : ℝ) then
      fail state (.endpointLoad state.physical.cursor)
    else { state with phase := .allocations, allocationQueue := state.physical.registry.registered.toList }

def checkAllocation (m : ℕ) (state : State) (key : PieceId) : State := by
  classical
  let job := state.physical.registry.records key
  exact if job.assignment.isSome ∨ state.physical.cursor < Jobs.windowFirst job.height then state
    else match requiredBinFailure state (Bins.completeBins m job.height) with
    | some reason => fail state reason
    | none =>
      let assigned := ActualJobAllocation.assignment state.physical.labels m job key
      if assigned.card = job.demand then
        { state with physical := state.physical.commitAssignment key assigned }
      else fail state (.allocation key)

def chooseMain (m : ℕ) (state : State) : State := by
  classical
  let first := state.physical.cursor
  let bin := MainSelectionMeasurability.containingBin m first
  exact match requiredBinFailure state {bin, bin + 1} with
  | some reason => fail state reason
  | none =>
    if MainRows.heightMargin (first : ℝ) ≤ 1 / 20 then
      let width := (state.physical.geometry.rectangles .primary).shortSide
      let candidates := MainRows.mainCandidates {i | state.physical.labels i = .main} first
        (Bins.binStart m (bin + 2))
      let count := MainSelectionMeasurability.checkedCount candidates width (MainRows.mainReserve first)
      { state with
        phase := .height
        selected := MainSelectionMeasurability.mainSelectedMembers {i | state.physical.labels i = .main} m first width,
        selectedNext := MainRows.orderedIndices candidates count, parent := none, row := none }
    else fail state .rowGeometry

def chooseInherited (state : State) (key : PieceId) : State :=
  match (state.physical.registry.records key).assignment with
  | none => fail state (.allocation key)
  | some assigned =>
    let rectangle := state.physical.geometry.rectangles key
    match CheckedRows.checkRow rectangle.longSide rectangle.shortSide assigned with
    | none => fail state .rowGeometry
    | some row => { state with phase := .prepareSplit, row := some row, parent := some key }

def selectRow (m : ℕ) (state : State) : State := by
  classical
  exact if PieceId.tile state.physical.cursor ∈ state.physical.geometry.active then
    { state with phase := .advance }
  else match state.physical.labels state.physical.cursor with
    | .unrevealed => fail state .unavailableLabel
    | .main => chooseMain m state
    | .inherited key => chooseInherited state key

def finishHeight (state : State) (mark : ℝ) : State :=
  let width := (state.physical.geometry.rectangles .primary).shortSide
  let height := MainRows.markedHeight (state.physical.cursor : ℝ) (heightMark state.physical.cursor mark)
  match CheckedRows.checkRow width height state.selected with
  | none => fail state .rowGeometry
  | some row => { state with phase := .prepareSplit, row := some row }

def prepareSplit (state : State) : State := by
  classical
  exact match state.row with
  | none => fail state .rowGeometry
  | some row =>
    if state.cutHeight + row.H > Reservoir.endpointBudget then fail state .heightBudget
    else if state.endpointBoundary + (2 * row.H + row.endpoint) > Reservoir.endpointBudget then
      fail state .boundaryBudget
    else { state with phase := .split }

def finishSplit (state : State) (mark : ℝ) : State := by
  classical
  let theta := splitMark mark
  have ht₀ : 0 ≤ theta := le_trans (by norm_num) (splitMark_bounds mark).1
  have ht₁ : theta ≤ 1 := le_trans (splitMark_bounds mark).2 (by norm_num)
  exact match state.row with
  | none => fail state .rowGeometry
  | some row =>
    let after : Option Physical.State := match state.parent with
      | some key => some (state.physical.commitInherited key row theta ht₀ ht₁)
      | none => if hfit : row.H ≤ (state.physical.geometry.rectangles .primary).longSide then
          some (state.physical.commitMain row hfit theta ht₀ ht₁ state.selectedNext) else none
    match after with
    | none => fail state .rowGeometry
    | some physical => { state with
        phase := .advance
        physical := physical
        cutHeight := state.cutHeight + row.H,
        endpointBoundary := state.endpointBoundary + (2 * row.H + row.endpoint) }

def step (m horizon : ℕ) (state : State) (reply : QueryMachine.Reply) : State := by
  classical
  exact match state.phase with
  | .prepare => if horizon < state.physical.cursor then { state with phase := .success }
    else { state with phase := .revealNext }
  | .revealNext => match RevealSchedule.nextDue m state.physical.cursor state.cached with
    | none => { state with phase := .checkLoads }
    | some bin => prepareQuota m state bin
  | .quota => match state.quotaQueue with
    | [] => finishQuotas m state
    | key :: rest => { state with
        quotaQueue := rest
        quotaMarks := Function.update state.quotaMarks key (unitMark (reply.getD 0)) }
  | .permutation => finishPermutation m state (reply.getD 0)
  | .checkLoads => checkLoads state
  | .allocations => match state.allocationQueue with
    | [] => { state with phase := .selectRow }
    | key :: rest => checkAllocation m { state with allocationQueue := rest } key
  | .selectRow => selectRow m state
  | .height => finishHeight state (reply.getD 0)
  | .prepareSplit => prepareSplit state
  | .split => finishSplit state (reply.getD 0)
  | .advance => if PieceId.tile state.physical.cursor ∈ state.physical.geometry.active then
      { state with physical := state.physical.advance, phase := .prepare }
    else fail state .unplacedIndex
  | .success => state
  | .failure _ => state

def run (m horizon steps : ℕ) (sample : AdaptiveQueries.Sample) : State :=
  QueryMachine.machineState (initial m) command (step m horizon) steps sample

theorem run_zero (m horizon : ℕ) (sample : AdaptiveQueries.Sample) :
    run m horizon 0 sample = initial m := rfl

theorem cacheBad_preserves_physical (state : State) (reason : Failure) :
    (cacheBad state reason).physical = state.physical := rfl

theorem command_prepareSplit (state : State) (h : state.phase = .prepareSplit) : command state = none := by
  simp [command, h]

theorem terminal_step (m horizon : ℕ) (state : State) (reply : QueryMachine.Reply)
    (h : state.phase = .success ∨ ∃ reason, state.phase = .failure reason) :
    step m horizon state reply = state := by
  rcases h with hs | ⟨reason, hf⟩ <;> simp [step, *]

end

end TailPacking.ConstructionRuntime
