import ProofFormalization.RuntimeControl
import ProofFormalization.MainSelectionMeasurability

/-! Control-flow data carried by actual checked row selections. -/

namespace TailPacking.ConstructionRuntime

open Set PackingState Scheduling MainSelectionMeasurability

noncomputable section

set_option maxHeartbeats 800000
attribute [local irreducible] Bins.binStart Bins.binLength

theorem selectedMembers_subset (members : Finset ℕ) (width reserve : ℝ) :
    selectedMembers members width reserve ⊆ members := by
  classical
  by_cases hgood : Good (members, width, reserve)
  · intro index hindex
    rcases Finset.mem_image.mp hindex with ⟨position, hposition, rfl⟩
    have hcount : checkedCount members width reserve < members.card := by
      rw [checkedCount, dif_pos hgood]
      exact (MainRows.selectFiniteGreedy members width reserve hgood.1 hgood.2.1 hgood.2.2).before_end
    exact MainRows.orderedIndices_mem members ((Finset.mem_range.mp hposition).trans hcount)
  · simp [selectedMembers, checkedCount, hgood]

theorem mainSelectedMembers_subset (main : Set ℕ) (origin first : ℕ) (width : ℝ) :
    mainSelectedMembers main origin first width ⊆
      MainRows.mainCandidates main first (Bins.binStart origin (containingBin origin first + 2)) :=
  selectedMembers_subset _ _ _

theorem requiredBinFailure_eq_none {state : State} {bins : Finset ℕ}
    (h : requiredBinFailure state bins = none) :
    ∀ bin ∈ bins, bin ∈ state.cached ∧ state.bad bin = none := by
  classical
  unfold requiredBinFailure at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i hempty
    intro bin hbin
    have hnot : ¬ (bin ∉ state.cached ∨ (state.bad bin).isSome) := by
      intro hbad
      exact hempty ⟨bin, Finset.mem_filter.mpr ⟨hbin, hbad⟩⟩
    refine ⟨by tauto, ?_⟩
    cases hb : state.bad bin with
    | none => rfl
    | some reason => exact False.elim (hnot (Or.inr (by simp [hb])))

def SelectedMain (origin : ℕ) (state : State) : Prop :=
  ∀ index ∈ state.selected, state.physical.labels index = .main ∧
    ∃ bin ∈ state.cached, index ∈ LabelLedger.indices origin bin

structure SelectionData (origin : ℕ) (state : State) : Prop where
  height : state.phase = .height → state.parent = none ∧ SelectedMain origin state
  inherited : (state.phase = .prepareSplit ∨ state.phase = .split) →
    ∀ key row, state.parent = some key → state.row = some row →
      (state.physical.registry.records key).assignment = some (rowMembers row)
  main : (state.phase = .prepareSplit ∨ state.phase = .split) →
    state.parent = none → ∀ row, state.row = some row →
      rowMembers row = state.selected ∧ SelectedMain origin state

theorem chooseMain_selectionData {origin : ℕ} (horigin : 1 ≤ origin) (state : State)
    (hcursor : origin ≤ state.physical.cursor) : SelectionData origin (chooseMain origin state) := by
  classical
  unfold chooseMain
  dsimp only
  split
  · exact ⟨by simp [fail], by simp [fail], by simp [fail]⟩
  · rename_i hready
    split_ifs with hmargin
    · refine ⟨?_, by simp, by simp⟩
      intro _
      refine ⟨rfl, ?_⟩
      intro index hindex
      have hcandidate := mainSelectedMembers_subset
        {i | state.physical.labels i = .main} origin state.physical.cursor
        (state.physical.geometry.rectangles .primary).shortSide hindex
      have hdata : index ∈ Finset.Ico state.physical.cursor
          (Bins.binStart origin (containingBin origin state.physical.cursor + 2)) ∧
          state.physical.labels index = .main := by
        simpa only [MainRows.mainCandidates, Finset.mem_filter, Set.mem_setOf_eq] using hcandidate
      have hbounds := Finset.mem_Ico.mp hdata.1
      refine ⟨hdata.2, ?_⟩
      have hstart := (containingBin_spec horigin hcursor).1
      have hcached := requiredBinFailure_eq_none hready
      by_cases hbefore : index < Bins.binStart origin (containingBin origin state.physical.cursor + 1)
      · refine ⟨containingBin origin state.physical.cursor, (hcached _ (by simp)).1, ?_⟩
        exact Finset.mem_Ico.mpr ⟨hstart.trans hbounds.1, hbefore⟩
      · refine ⟨containingBin origin state.physical.cursor + 1, (hcached _ (by simp)).1, ?_⟩
        exact Finset.mem_Ico.mpr ⟨by omega, by convert hbounds.2 using 1 <;> omega⟩
    · exact ⟨by simp [fail], by simp [fail], by simp [fail]⟩

theorem chooseInherited_selectionData (origin : ℕ) (state : State) (key : PieceId) :
    SelectionData origin (chooseInherited state key) := by
  unfold chooseInherited
  split
  · exact ⟨by simp [fail], by simp [fail], by simp [fail]⟩
  · rename_i assigned hassigned
    dsimp only
    split
    · exact ⟨by simp [fail], by simp [fail], by simp [fail]⟩
    · rename_i row hrow
      refine ⟨by simp, ?_, by simp⟩
      intro _ key' row' hkey hrow'
      have hk : key = key' := Option.some.inj hkey
      have hr : row = row' := Option.some.inj hrow'
      subst key'
      subst row'
      have hmembers := (CheckedRows.checkRow_some_data _ _ assigned row hrow).2.2.2.2.2
      simpa only [hmembers] using hassigned


theorem selectionData_of_other_phase (origin : ℕ) (state : State)
    (hh : state.phase ≠ .height) (hp : state.phase ≠ .prepareSplit) (hs : state.phase ≠ .split) :
    SelectionData origin state := by
  constructor
  · exact fun h => False.elim (hh h)
  · rintro (h | h) <;> contradiction
  · rintro (h | h) <;> contradiction

theorem selectionData_fail (origin : ℕ) (state : State) (reason : Failure) :
    SelectionData origin (fail state reason) :=
  selectionData_of_other_phase origin _ (by simp [fail]) (by simp [fail]) (by simp [fail])

theorem finishHeight_selectionData {origin : ℕ} {state : State} (h : SelectionData origin state)
    (hphase : state.phase = .height) (mark : ℝ) : SelectionData origin (finishHeight state mark) := by
  have hparent := (h.height hphase).1
  have hselected := (h.height hphase).2
  unfold finishHeight
  dsimp only
  split
  · exact selectionData_fail _ _ _
  · rename_i row hrow
    refine ⟨by simp, ?_, ?_⟩
    · intro _ key row' hp
      simp only [hparent] at hp
      cases hp
    · intro _ _ row' hrow'
      have hr : row = row' := Option.some.inj hrow'
      subst row'
      exact ⟨(CheckedRows.checkRow_some_data _ _ _ row hrow).2.2.2.2.2, hselected⟩

theorem prepareSplit_selectionData {origin : ℕ} {state : State} (h : SelectionData origin state)
    (hphase : state.phase = .prepareSplit) : SelectionData origin (prepareSplit state) := by
  unfold prepareSplit
  split
  · exact selectionData_fail _ _ _
  · split_ifs
    · exact selectionData_fail _ _ _
    · exact selectionData_fail _ _ _
    · exact ⟨by simp, fun _ => h.inherited (Or.inl hphase), fun _ => h.main (Or.inl hphase)⟩

theorem finishSplit_selectionData (origin : ℕ) (state : State) (mark : ℝ) :
    SelectionData origin (finishSplit state mark) := by
  unfold finishSplit
  dsimp only
  split
  · exact selectionData_fail _ _ _
  · split
    · exact selectionData_fail _ _ _
    · exact selectionData_of_other_phase _ _ (by simp) (by simp) (by simp)


theorem initial_selectionData (origin : ℕ) : SelectionData origin (initial origin) :=
  selectionData_of_other_phase _ _ (by simp [initial]) (by simp [initial]) (by simp [initial])

theorem step_selectionData {origin : ℕ} (horigin : 1 ≤ origin) (horizon : ℕ) (state : State)
    (hcursor : origin ≤ state.physical.cursor) (reply : QueryMachine.Reply)
    (h : SelectionData origin state) : SelectionData origin (step origin horizon state reply) := by
  classical
  cases hphase : state.phase <;> simp only [step, hphase]
  case selectRow =>
    unfold selectRow
    split
    · exact selectionData_of_other_phase _ _ (by simp) (by simp) (by simp)
    · split
      · exact selectionData_fail _ _ _
      · exact chooseMain_selectionData horigin state hcursor
      · exact chooseInherited_selectionData origin state _
  case height => exact finishHeight_selectionData h hphase _
  case prepareSplit => exact prepareSplit_selectionData h hphase
  case split => exact finishSplit_selectionData origin state _
  case success => exact h
  case failure reason => exact h
  all_goals try simp only [finishQuotas, finishPermutation, cacheBad, checkLoads, checkAllocation,
    prepareQuota, fail]
  all_goals repeat' split
  all_goals apply selectionData_of_other_phase <;> simp [hphase]

theorem run_selectionData {origin : ℕ} (horigin : 1 ≤ origin) (horizon time : ℕ)
    (sample : AdaptiveQueries.Sample) : SelectionData origin (run origin horizon time sample) := by
  induction time with
  | zero => exact initial_selectionData origin
  | succ time ih =>
    have hcursor := (run_cursor_bounds origin horizon time sample).1
    unfold run
    rw [QueryMachine.machineState_succ]
    exact step_selectionData horigin horizon _ hcursor _ ih

theorem run_height_selectedMain {origin horizon time : ℕ} (horigin : 1 ≤ origin)
    (sample : AdaptiveQueries.Sample) (hphase : (run origin horizon time sample).phase = .height) :
    (run origin horizon time sample).parent = none ∧ SelectedMain origin (run origin horizon time sample) :=
  (run_selectionData horigin horizon time sample).height hphase

theorem run_inherited_row_assignment {origin horizon time : ℕ} (horigin : 1 ≤ origin)
    (sample : AdaptiveQueries.Sample)
    (hphase : (run origin horizon time sample).phase = .prepareSplit ∨
      (run origin horizon time sample).phase = .split)
    (key : PieceId) (row : RowOperation.PrescribedRow)
    (hparent : (run origin horizon time sample).parent = some key)
    (hrow : (run origin horizon time sample).row = some row) :
    ((run origin horizon time sample).physical.registry.records key).assignment = some (rowMembers row) :=
  (run_selectionData horigin horizon time sample).inherited hphase key row hparent hrow

theorem run_main_row_members {origin horizon time : ℕ} (horigin : 1 ≤ origin)
    (sample : AdaptiveQueries.Sample)
    (hphase : (run origin horizon time sample).phase = .prepareSplit ∨
      (run origin horizon time sample).phase = .split)
    (hparent : (run origin horizon time sample).parent = none)
    (row : RowOperation.PrescribedRow) (hrow : (run origin horizon time sample).row = some row) :
    rowMembers row = (run origin horizon time sample).selected ∧
      SelectedMain origin (run origin horizon time sample) :=
  (run_selectionData horigin horizon time sample).main hphase hparent row hrow


end

end TailPacking.ConstructionRuntime
