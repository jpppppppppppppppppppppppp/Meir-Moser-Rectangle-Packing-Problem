import ProofFormalization.RuntimeSpan
import ProofFormalization.PrimaryEvolution
import ProofFormalization.MainFrontier

/-! Initialized and preserved extra geometric invariants of the real program. -/

namespace TailPacking.RuntimeGeometry

open PackingState Scheduling PhysicalBudgets

noncomputable section

structure GeometricFrame (m : ℕ) (state : Physical.State) : Prop where
  primary_active : PieceId.primary ∈ state.geometry.active
  balanced : (state.geometry.rectangles .primary).Balanced
  span : state.BoundedSpan
  frontier : state.MainFrontier m
  creation_early : state.registry.CreationEarly

theorem initial_frame (m : ℕ) (hm : 1 ≤ m) : GeometricFrame m (ConstructionRuntime.initial m).physical := by
  have hside : 0 < tailSide m := by unfold tailSide; positivity
  refine ⟨?_, PackingState.State.initial_primary_balanced _ hside,
    Physical.State.boundedSpan_initial m, Physical.State.initial_mainFrontier m, initial_creationEarly m⟩
  simp [ConstructionRuntime.initial, Physical.State.initial, PackingState.State.initial]

theorem GeometricFrame.transport {m : ℕ} {before after : Physical.State}
    (frame : GeometricFrame m before) (hgeometry : after.geometry = before.geometry)
    (hcursor : before.cursor ≤ after.cursor) (hfrontier : after.MainFrontier m)
    (hearly : after.registry.CreationEarly) : GeometricFrame m after := by
  exact ⟨hgeometry ▸ frame.primary_active, hgeometry ▸ frame.balanced,
    frame.span.transport hgeometry hcursor, hfrontier, hearly⟩

theorem main_batch_cursor_eq_next {m : ℕ} {state : Physical.State} (core : state.Core m)
    (frontier : state.MainFrontier m) {a : ℝ}
    (batch : MainRows.MainRowBatch {i | state.labels i = .main} m state.cursor a
      (state.geometry.rectangles .primary).shortSide)
    (hbefore : ∀ i ∈ state.mainReserved, i < state.cursor) : state.cursor = state.nextMain := by
  apply le_antisymm frontier.cursor_le_next
  by_contra hnot
  have hlt : state.cursor < state.nextMain := by omega
  have hfirstMember : state.cursor ∈ batch.members :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr batch.selection.positive, batch.first_index⟩
  have hlabel := (batch.member_bounds hfirstMember).2.1
  have hreserved := frontier.earlier_main_reserved state.cursor core.cursor_lower hlt hlabel
  have := hbefore state.cursor hreserved
  omega

theorem commitInherited_frame {m : ℕ} {state : Physical.State} (core : state.Core m)
    (hm : 1 ≤ m) (hN : AutomaticJobCreation.threshold ≤ state.cursor)
    (frame : GeometricFrame m state)
    (parent : PieceId) (hjob : parent.IsJob) (hactive : parent ∈ state.geometry.active)
    (row : RowPacking.ProcessedRow)
    (hassigned : (state.registry.records parent).assignment = some (rowMembers (.ofProcessed row)))
    (hwidth : row.W = (state.geometry.rectangles parent).longSide)
    (hheight : row.H = (state.geometry.rectangles parent).shortSide)
    (hcurrent : state.cursor ∈ rowMembers (.ofProcessed row))
    (theta : ℝ) (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ)) :
    GeometricFrame m (state.commitInherited parent (.ofProcessed row) theta (by linarith) (by linarith)) := by
  have hfresh := inherited_indices_fresh core parent hjob hactive (.ofProcessed row) hassigned
  have hp := RowOperation.startAndSplit_keeps_primary core.source_tracked frame.primary_active
    state.registry.registered parent hjob (.ofProcessed row)
    (state.geometry.rectangles parent).x (state.geometry.rectangles parent).y
    (state.geometry.rectangles parent).longOrientation theta (by linarith) (by linarith) hfresh
  refine ⟨hp.1, hp.2 ▸ frame.balanced, ?_, ?_, ?_⟩
  · exact commitInherited_boundedSpan core hN frame.span parent hjob hactive row hassigned hheight hcurrent
      theta (by linarith) (by linarith)
  · exact Physical.State.commitInherited_mainFrontier frame.frontier parent (.ofProcessed row) theta
      (by linarith) (by linarith)
  · exact commitInherited_creationEarly core hm hN frame.creation_early parent hjob hactive row hassigned
      hwidth hheight theta htLower htUpper

theorem commitMain_frame {m : ℕ} {a U : ℝ} {state : Physical.State} (core : state.Core m)
    (hm : 1 ≤ m) (hN : AutomaticJobCreation.threshold ≤ state.cursor)
    (frame : GeometricFrame m state)
    (batch : MainRows.MainRowBatch {i | state.labels i = .main} m state.cursor a
      (state.geometry.rectangles .primary).shortSide)
    (hlarge : 12 ≤ a * Real.sqrt (state.cursor : ℝ))
    (hUlower : 1 + MainRows.heightMargin (state.cursor : ℝ) ≤ U)
    (hUupper : U ≤ 11 / 10 - MainRows.heightMargin (state.cursor : ℝ))
    (hfit : MainRows.markedHeight (state.cursor : ℝ) U ≤ (state.geometry.rectangles .primary).longSide)
    (hbefore : ∀ i ∈ state.mainReserved, i < state.cursor)
    (theta : ℝ) (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ)) :
    GeometricFrame m (state.commitMain (batch.toPrescribedRow hUlower hUupper) hfit theta (by linarith) (by linarith)
      (batch.indices batch.selection.count)) := by
  let row := batch.toPrescribedRow hUlower hUupper
  have hsmall := batch_height_le_half_width batch hlarge hUlower hUupper
  refine ⟨MainRowOperation.startAndSplit_primary_active state.geometry state.registry.registered row _ hfit
      _ _ _ theta (by linarith) (by linarith), ?_, ?_, ?_, ?_⟩
  · exact MainRowOperation.startAndSplit_primary_balanced state.geometry state.registry.registered row _ hfit
      _ _ _ theta (by linarith) (by linarith) frame.balanced.1 min_le_max frame.balanced.2 hsmall
  · exact commitMain_boundedSpan frame.span batch hUlower hUupper hfit theta (by linarith) (by linarith) _
  · exact Physical.State.commitMain_mainFrontier frame.frontier
      (main_batch_cursor_eq_next core frame.frontier batch hbefore) batch hUlower hUupper hfit theta
      (by linarith) (by linarith)
  · exact commitMain_creationEarly core hm hN frame.creation_early frame.primary_active batch hUlower hUupper
      hfit hbefore theta htLower htUpper

theorem Certificate.finish_frame {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (hm : 1 ≤ m)
    (hN : AutomaticJobCreation.threshold ≤ runtime.physical.cursor)
    (frame : GeometricFrame m runtime.physical) (hlarge : 12 ≤ a * Real.sqrt (runtime.physical.cursor : ℝ))
    (row : RowOperation.PrescribedRow) (hrow : runtime.row = some row)
    (ready : RowReady m a runtime row) (hcurrent : runtime.physical.cursor ∈ rowMembers row)
    (mark : ℝ) : GeometricFrame m (ConstructionRuntime.finishSplit runtime mark).physical := by
  have ht := ConstructionRuntime.splitMark_bounds mark
  cases ready with
  | inherited key hparent hjob hactive indices hassigned hchecked =>
      let processed := AutomaticJobCreation.materializeAssignment certificate.core hN key hjob hactive indices hassigned
      have heq := checked_assignment_eq certificate.core hN key hjob hactive indices hassigned row hchecked
      have hspec := AutomaticJobCreation.materializeAssignment_spec certificate.core hN key hjob hactive indices hassigned
      have hassignedRow : (runtime.physical.registry.records key).assignment = some (rowMembers (.ofProcessed processed)) :=
        hspec.2.2.symm ▸ hassigned
      rw [finishSplit_inherited runtime (.ofProcessed processed) (hrow.trans (congrArg some heq)) key hparent mark]
      exact commitInherited_frame certificate.core hm hN frame key hjob hactive processed hassignedRow
        hspec.1 hspec.2.1 (heq ▸ hcurrent) _ ht.1 ht.2
  | main hparent hprimary batch U hUlower hUupper hfit hbefore hagrees hnext =>
      have hfitRow := hagrees.height.trans_le hfit
      rw [finishSplit_main runtime row hrow hparent hfitRow mark]
      change GeometricFrame m (runtime.physical.commitMain row hfitRow (ConstructionRuntime.splitMark mark) _ _ runtime.selectedNext)
      rw [Physical.State.commitMain_eq_of_prefix runtime.physical hagrees hfitRow hfit _ _ _, hnext]
      exact commitMain_frame certificate.core hm hN frame batch hlarge hUlower hUupper hfit hbefore _ ht.1 ht.2

/-- A single large starting-index threshold automatically supplies both
creation scales and the half-width aspect condition for each actual row step. -/
theorem eventually_finish_frame (a : ℝ) (ha : 0 < a) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ runtime,
      Certificate m a runtime → GeometricFrame m runtime.physical →
      ∀ row, runtime.row = some row → RowReady m a runtime row → runtime.physical.cursor ∈ rowMembers row →
      ∀ mark, Nonempty (Certificate m a (ConstructionRuntime.finishSplit runtime mark)) ∧
        GeometricFrame m (ConstructionRuntime.finishSplit runtime mark).physical := by
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp (MainRows.eventually_mainScale (a / 3) (by linarith))
  refine ⟨max 1 (max b AutomaticJobCreation.threshold), le_max_left _ _, ?_⟩
  intro m hm runtime certificate frame row hrow ready hcurrent mark
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hbm : b ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hN : AutomaticJobCreation.threshold ≤ runtime.physical.cursor :=
    (le_max_right _ _).trans (((le_max_right _ _).trans hm).trans certificate.core.cursor_lower)
  have hscale := hb runtime.physical.cursor (hbm.trans certificate.core.cursor_lower)
  have hlarge : 12 ≤ a * Real.sqrt (runtime.physical.cursor : ℝ) := by linarith [hscale.lowerWidth]
  exact ⟨certificate.finish_ready hm1 ha hN row hrow ready mark,
    certificate.finish_frame hm1 hN frame hlarge row hrow ready hcurrent mark⟩

end

end TailPacking.RuntimeGeometry
