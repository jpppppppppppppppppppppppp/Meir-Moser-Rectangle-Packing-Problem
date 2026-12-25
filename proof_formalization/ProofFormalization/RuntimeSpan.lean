import ProofFormalization.RuntimeCreation
import ProofFormalization.CausalBounds

/-! The actual physical partition only materializes a sublinear future prefix. -/

namespace TailPacking.Physical.State

open PackingState

noncomputable section

def BoundedSpan (state : Physical.State) : Prop :=
  ∀ i, PieceId.tile i ∈ state.geometry.active →
    (i : ℝ) ≤ (state.cursor : ℝ) + 3 * (state.cursor : ℝ) ^ (3 / 4 : ℝ)

theorem boundedSpan_initial (m : ℕ) : (Physical.State.initial m).BoundedSpan := by
  intro i hi
  simp [Physical.State.initial, PackingState.State.initial] at hi

theorem BoundedSpan.transport {before after : Physical.State} (hspan : before.BoundedSpan)
    (hgeometry : after.geometry = before.geometry) (hcursor : before.cursor ≤ after.cursor) : after.BoundedSpan := by
  intro i hi
  rw [hgeometry] at hi
  have hbound := hspan i hi
  have hNat : (before.cursor : ℝ) ≤ after.cursor := by exact_mod_cast hcursor
  have hpower := Real.rpow_le_rpow (Nat.cast_nonneg before.cursor) hNat
    (show (0 : ℝ) ≤ 3 / 4 by norm_num)
  linarith

theorem BoundedSpan.advance {state : Physical.State} (hspan : state.BoundedSpan) : state.advance.BoundedSpan :=
  hspan.transport rfl (Nat.le_succ _)

end

end TailPacking.Physical.State

namespace TailPacking.RuntimeGeometry

open PackingState Scheduling

noncomputable section

theorem commitInherited_boundedSpan {m : ℕ} {state : Physical.State} (core : state.Core m)
    (hN : AutomaticJobCreation.threshold ≤ state.cursor) (hspan : state.BoundedSpan)
    (parent : PieceId) (hjob : parent.IsJob) (hactive : parent ∈ state.geometry.active)
    (row : RowPacking.ProcessedRow)
    (hassigned : (state.registry.records parent).assignment = some (rowMembers (.ofProcessed row)))
    (hheight : row.H = (state.geometry.rectangles parent).shortSide)
    (hcurrent : state.cursor ∈ rowMembers (.ofProcessed row))
    (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) :
    (state.commitInherited parent (.ofProcessed row) theta ht₀ ht₁).BoundedSpan := by
  have ready := AutomaticJobCreation.threshold_conditions hN
  have hcursor : 1 ≤ state.cursor := by have := ready.large; omega
  have hscale := ready.parent_scale row.H row.height_pos
    (AutomaticJobCreation.inherited_height_window_bound core hcursor parent hjob hactive row.H hheight)
  have hprops := AutomaticJobCreation.assigned_row_properties core parent hjob hactive (.ofProcessed row) hassigned hheight
  obtain ⟨j, hj⟩ := (mem_rowMembers (.ofProcessed row) state.cursor).mp hcurrent
  have hcurrentAdmissible : state.cursor ∈ Windows.admissible row.H := hj ▸ hprops.2 j j.isLt
  intro i hi
  have htiles := RowOperation.startAndSplit_tile_mem_iff state.geometry state.registry.registered parent hjob
    (.ofProcessed row) (state.geometry.rectangles parent).x (state.geometry.rectangles parent).y
      (state.geometry.rectangles parent).longOrientation theta ht₀ ht₁ i
  rcases htiles.mp hi with hold | ⟨j, rfl⟩
  · exact hspan i hold
  · have hlocal := (abs_le.mp (CausalBounds.admissible_index_span row.height_pos hscale.window
      hcurrentAdmissible (hprops.2 j j.isLt))).2
    change (row.indices j : ℝ) - (state.cursor : ℝ) ≤ (state.cursor : ℝ) ^ (3 / 4 : ℝ) at hlocal
    have hpower := Real.rpow_nonneg (Nat.cast_nonneg state.cursor) (3 / 4 : ℝ)
    change (row.indices j : ℝ) ≤ (state.cursor : ℝ) + 3 * (state.cursor : ℝ) ^ (3 / 4 : ℝ)
    linarith

theorem commitMain_boundedSpan {m : ℕ} {a U : ℝ} {state : Physical.State}
    (hspan : state.BoundedSpan)
    (batch : MainRows.MainRowBatch {i | state.labels i = .main} m state.cursor a
      (state.geometry.rectangles .primary).shortSide)
    (hUlower : 1 + MainRows.heightMargin (state.cursor : ℝ) ≤ U)
    (hUupper : U ≤ 11 / 10 - MainRows.heightMargin (state.cursor : ℝ))
    (hfit : MainRows.markedHeight (state.cursor : ℝ) U ≤ (state.geometry.rectangles .primary).longSide)
    (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) (nextMain : ℕ) :
    (state.commitMain (batch.toPrescribedRow hUlower hUupper) hfit theta ht₀ ht₁ nextMain).BoundedSpan := by
  intro i hi
  have htiles := MainRowOperation.startAndSplit_tile_mem_iff state.geometry state.registry.registered
    (batch.toPrescribedRow hUlower hUupper) (state.geometry.rectangles .primary).longSide hfit
      (state.geometry.rectangles .primary).x (state.geometry.rectangles .primary).y
      (state.geometry.rectangles .primary).shortOrientation theta ht₀ ht₁ i
  rcases htiles.mp hi with hold | ⟨j, rfl⟩
  · exact hspan i hold
  · have hmember : batch.indices j ∈ batch.members := Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr j.isLt, rfl⟩
    have hlocal := (batch.member_bounds hmember).2.2.1
    have hpower := Real.rpow_le_rpow_of_exponent_le batch.scale.large
      (show (13 / 20 : ℝ) ≤ 3 / 4 by norm_num)
    change (batch.indices j : ℝ) ≤ (state.cursor : ℝ) + 3 * (state.cursor : ℝ) ^ (3 / 4 : ℝ)
    linarith

/-- The selected row must actually contain the current cursor. This is an
allocation/scheduling fact, not a consequence of mere geometric readiness. -/
theorem Certificate.finish_boundedSpan {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime)
    (hN : AutomaticJobCreation.threshold ≤ runtime.physical.cursor)
    (hspan : runtime.physical.BoundedSpan)
    (row : RowOperation.PrescribedRow) (hrow : runtime.row = some row)
    (ready : RowReady m a runtime row) (hcurrent : runtime.physical.cursor ∈ rowMembers row)
    (mark : ℝ) : (ConstructionRuntime.finishSplit runtime mark).physical.BoundedSpan := by
  have ht := ConstructionRuntime.splitMark_bounds mark
  cases ready with
  | inherited key hparent hjob hactive indices hassigned hchecked =>
      let processed := AutomaticJobCreation.materializeAssignment certificate.core hN key hjob hactive indices hassigned
      have heq := checked_assignment_eq certificate.core hN key hjob hactive indices hassigned row hchecked
      have hspec := AutomaticJobCreation.materializeAssignment_spec certificate.core hN key hjob hactive indices hassigned
      have hassignedRow : (runtime.physical.registry.records key).assignment = some (rowMembers (.ofProcessed processed)) :=
        hspec.2.2.symm ▸ hassigned
      rw [finishSplit_inherited runtime (.ofProcessed processed) (hrow.trans (congrArg some heq)) key hparent mark]
      exact commitInherited_boundedSpan certificate.core hN hspan key hjob hactive processed hassignedRow hspec.2.1
        (heq ▸ hcurrent) _ (by linarith) (by linarith)
  | main hparent hprimary batch U hUlower hUupper hfit hbefore hagrees hnext =>
      have hfitRow := hagrees.height.trans_le hfit
      rw [finishSplit_main runtime row hrow hparent hfitRow mark]
      change (runtime.physical.commitMain row hfitRow (ConstructionRuntime.splitMark mark) _ _ runtime.selectedNext).BoundedSpan
      rw [Physical.State.commitMain_eq_of_prefix runtime.physical hagrees hfitRow hfit _ _ _]
      exact commitMain_boundedSpan hspan batch hUlower hUupper hfit _ (by linarith) (by linarith) _


/-- For a main row cursor membership follows from the true first greedy
index. For an inherited row it follows from the actual assignment that is due. -/
theorem RowReady.cursor_member {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    {row : RowOperation.PrescribedRow} (ready : RowReady m a runtime row)
    (hassignedCurrent : ∀ key, runtime.parent = some key → ∀ indices,
      (runtime.physical.registry.records key).assignment = some indices → runtime.physical.cursor ∈ indices) :
    runtime.physical.cursor ∈ rowMembers row := by
  cases ready with
  | inherited key hparent hjob hactive indices hassigned hchecked =>
      have hmembers := (CheckedRows.checkRow_some_data _ _ indices row hchecked).2.2.2.2.2
      rw [hmembers]
      exact hassignedCurrent key hparent indices hassigned
  | main hparent hprimary batch U hUlower hUupper hfit hbefore hagrees hnext =>
      rw [hagrees.members]
      change runtime.physical.cursor ∈ batch.members
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr batch.selection.positive, batch.first_index⟩

theorem nonSplit_step_geometry_cursor (m horizon : ℕ) (runtime : ConstructionRuntime.State)
    (reply : QueryMachine.Reply) (hnotSplit : runtime.phase ≠ .split) :
    (ConstructionRuntime.step m horizon runtime reply).physical.geometry = runtime.physical.geometry ∧
      runtime.physical.cursor ≤ (ConstructionRuntime.step m horizon runtime reply).physical.cursor := by
  cases hphase : runtime.phase
  case split => exact False.elim (hnotSplit hphase)
  all_goals simp only [ConstructionRuntime.step, hphase]
  all_goals try simp only [ConstructionRuntime.finishQuotas, ConstructionRuntime.cacheBad,
    ConstructionRuntime.finishPermutation, ConstructionRuntime.checkLoads, ConstructionRuntime.checkAllocation,
    ConstructionRuntime.chooseMain, ConstructionRuntime.chooseInherited, ConstructionRuntime.selectRow,
    ConstructionRuntime.finishHeight, ConstructionRuntime.prepareSplit, ConstructionRuntime.prepareQuota,
    ConstructionRuntime.fail]
  all_goals repeat' ((try dsimp only); split)
  all_goals
    first
    | exact ⟨rfl, le_rfl⟩
    | exact ⟨rfl, Nat.le_succ _⟩
    | exact ⟨True.intro, le_rfl⟩

theorem nonSplit_step_boundedSpan (m horizon : ℕ) (runtime : ConstructionRuntime.State)
    (reply : QueryMachine.Reply) (hspan : runtime.physical.BoundedSpan)
    (hnotSplit : runtime.phase ≠ .split) :
    (ConstructionRuntime.step m horizon runtime reply).physical.BoundedSpan := by
  have hgeometry := nonSplit_step_geometry_cursor m horizon runtime reply hnotSplit
  exact hspan.transport hgeometry.1 hgeometry.2

theorem Certificate.step_boundedSpan {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime)
    (hN : AutomaticJobCreation.threshold ≤ runtime.physical.cursor)
    (hspan : runtime.physical.BoundedSpan)
    (hready : runtime.phase = .split → ∃ row, runtime.row = some row ∧ RowReady m a runtime row ∧
      runtime.physical.cursor ∈ rowMembers row)
    (horizon : ℕ) (reply : QueryMachine.Reply) :
    (ConstructionRuntime.step m horizon runtime reply).physical.BoundedSpan := by
  by_cases hsplit : runtime.phase = .split
  · obtain ⟨row, hrow, ready, hcurrent⟩ := hready hsplit
    simp only [ConstructionRuntime.step, hsplit]
    exact certificate.finish_boundedSpan hN hspan row hrow ready hcurrent _
  · exact nonSplit_step_boundedSpan m horizon runtime reply hspan hsplit

end

end TailPacking.RuntimeGeometry
