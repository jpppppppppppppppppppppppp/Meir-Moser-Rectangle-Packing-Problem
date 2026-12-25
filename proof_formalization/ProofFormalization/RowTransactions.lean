import ProofFormalization.EndpointLedger

/-!
# Actual row followed immediately by its endpoint split

The terminal position is computed from the actual selected widths. Persistent
registry labels are excluded when choosing every new endpoint identifier.
-/

namespace TailPacking.PackingState

open Set

noncomputable section

namespace State

theorem refineFamily_rectangle_at {ι : Type*} [Fintype ι] (state : State)
    (parent : PieceId) (labels : ι → PieceId) (rectangles : ι → Rectangle)
    (hinj : Function.Injective labels) (i : ι) :
    (state.refineFamily parent labels rectangles).rectangles (labels i) = rectangles i := by
  classical
  have hmem : labels i ∈ Finset.univ.image labels := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  simp only [refineFamily, refine, if_pos hmem, familyRectangles_at state labels rectangles hinj i]

end State

def horizontalShift (x y : ℝ) (swapped : Bool) (offset : ℝ) : ℝ × ℝ :=
  AffineBoxes.mapPoint x y swapped (offset, 0)

namespace RowOperation

def terminalOrigin (row : PrescribedRow) (x y : ℝ) (swapped : Bool) : ℝ × ℝ :=
  horizontalShift x y swapped (RowPacking.rowOffset (fun j => tileWidth (row.indices j) false) row.demand)

theorem start_terminal_active (state : State) (parent : PieceId) (row : PrescribedRow)
    (x y : ℝ) (swapped : Bool) (endpointId : ℕ) :
    PieceId.endpoint endpointId ∈ (start state parent row x y swapped endpointId).active :=
  State.refineFamily_new_label state parent _ _ (Sum.inr ())

theorem start_terminal_region (state : State) (parent : PieceId) (row : PrescribedRow)
    (x y : ℝ) (swapped : Bool) (endpointId : ℕ) :
    ((start state parent row x y swapped endpointId).rectangles (.endpoint endpointId)).region =
      AffineBoxes.mapPoint (terminalOrigin row x y swapped).1 (terminalOrigin row x y swapped).2 swapped ''
        RowPacking.box 0 0 row.endpoint row.H := by
  change ((state.refineFamily parent (labels row endpointId) (mappedRectangle row x y swapped)).rectangles
    (labels row endpointId (Sum.inr ()))).region = _
  rw [State.refineFamily_rectangle_at state parent _ _ (labels_injective row endpointId), mappedRectangle, Rectangle.map_region]
  simp only [localRectangle, Rectangle.region]
  rw [AffineBoxes.image_box, AffineBoxes.image_box]
  cases swapped <;> simp [terminalOrigin, horizontalShift, AffineBoxes.mapPoint]

end RowOperation

namespace MainRowOperation

theorem start_terminal_active (state : State) (row : RowOperation.PrescribedRow)
    (longSide : ℝ) (hfit : row.H ≤ longSide) (x y : ℝ) (swapped : Bool) (endpointId : ℕ) :
    PieceId.endpoint endpointId ∈ (start state row longSide hfit x y swapped endpointId).active :=
  State.refineFamily_new_label state .primary _ _ (Sum.inl (Sum.inr ()))

theorem start_terminal_region (state : State) (row : RowOperation.PrescribedRow)
    (longSide : ℝ) (hfit : row.H ≤ longSide) (x y : ℝ) (swapped : Bool) (endpointId : ℕ) :
    ((start state row longSide hfit x y swapped endpointId).rectangles (.endpoint endpointId)).region =
      AffineBoxes.mapPoint (RowOperation.terminalOrigin row x y swapped).1
        (RowOperation.terminalOrigin row x y swapped).2 swapped '' RowPacking.box 0 0 row.endpoint row.H := by
  change ((state.refineFamily .primary (labels row endpointId) (mappedRectangle row longSide hfit x y swapped)).rectangles
    (labels row endpointId (Sum.inl (Sum.inr ())))).region = _
  rw [State.refineFamily_rectangle_at state .primary _ _ (labels_injective row endpointId), mappedRectangle, Rectangle.map_region]
  simp only [localRectangle, RowOperation.localRectangle, Rectangle.region]
  rw [AffineBoxes.image_box, AffineBoxes.image_box]
  cases swapped <;> simp [RowOperation.terminalOrigin, horizontalShift, AffineBoxes.mapPoint]

end MainRowOperation

namespace EndpointOperation

theorem split_left_region (state : State) (parent : PieceId) (H e theta : ℝ)
    (hH : 0 ≤ H) (he : 0 ≤ e) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (x y : ℝ) (swapped : Bool) (leftId rightId : ℕ) (hne : leftId ≠ rightId) :
    ((split state parent H e theta hH he ht₀ ht₁ x y swapped leftId rightId).rectangles (.endpoint leftId)).region =
      AffineBoxes.mapPoint x y (!swapped) '' RowPacking.rowSet H (theta * e) := by
  change ((state.refineFamily parent (labels leftId rightId)
    (fun tag => (localRectangle H e theta hH he ht₀ ht₁ tag).map x y swapped)).rectangles
    (labels leftId rightId false)).region = _
  rw [State.refineFamily_rectangle_at state parent _ _ (labels_injective hne), Rectangle.map_region]
  simp only [localRectangle, Bool.false_eq_true, ↓reduceIte, Rectangle.region]
  rw [AffineBoxes.image_box, AffineBoxes.image_rowSet]
  cases swapped <;> simp

theorem split_right_region (state : State) (parent : PieceId) (H e theta : ℝ)
    (hH : 0 ≤ H) (he : 0 ≤ e) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (x y : ℝ) (swapped : Bool) (leftId rightId : ℕ) (hne : leftId ≠ rightId) :
    ((split state parent H e theta hH he ht₀ ht₁ x y swapped leftId rightId).rectangles (.endpoint rightId)).region =
      AffineBoxes.mapPoint (horizontalShift x y swapped (theta * e)).1
        (horizontalShift x y swapped (theta * e)).2 (!swapped) '' RowPacking.rowSet H ((1 - theta) * e) := by
  change ((state.refineFamily parent (labels leftId rightId)
    (fun tag => (localRectangle H e theta hH he ht₀ ht₁ tag).map x y swapped)).rectangles
    (labels leftId rightId true)).region = _
  rw [State.refineFamily_rectangle_at state parent _ _ (labels_injective hne), Rectangle.map_region]
  simp only [localRectangle, ↓reduceIte, Rectangle.region]
  rw [AffineBoxes.image_box, AffineBoxes.image_rowSet]
  cases swapped <;> simp [horizontalShift, AffineBoxes.mapPoint]

end EndpointOperation

/-- Split a known placed terminal, avoiding every persistent registry label
and the terminal's own identifier. -/
def splitPlacedTerminal (state : State) (forbidden : Finset PieceId) (terminalId : ℕ)
    (row : RowOperation.PrescribedRow) (x y : ℝ) (swapped : Bool)
    (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) : State :=
  EndpointOperation.splitAvoiding state (insert (.endpoint terminalId) forbidden) (.endpoint terminalId)
    row.H row.endpoint theta row.height_pos.le row.endpoint_positive.le ht₀ ht₁
    (RowOperation.terminalOrigin row x y swapped).1 (RowOperation.terminalOrigin row x y swapped).2 swapped

theorem splitPlacedTerminal_valid {side : ℝ} {state : State} (h : state.Valid side)
    (forbidden : Finset PieceId) (terminalId : ℕ) (hactive : PieceId.endpoint terminalId ∈ state.active)
    (row : RowOperation.PrescribedRow) (x y : ℝ) (swapped : Bool)
    (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (hgeometry : (state.rectangles (.endpoint terminalId)).region =
      AffineBoxes.mapPoint (RowOperation.terminalOrigin row x y swapped).1
        (RowOperation.terminalOrigin row x y swapped).2 swapped '' RowPacking.box 0 0 row.endpoint row.H) :
    (splitPlacedTerminal state forbidden terminalId row x y swapped theta ht₀ ht₁).Valid side :=
  EndpointOperation.splitAvoiding_valid h _ _ hactive _ _ _ _ _ ht₀ ht₁ _ _ swapped hgeometry

namespace RowOperation

def startAndSplit (state : State) (forbidden : Finset PieceId) (parent : PieceId) (row : PrescribedRow)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) : State :=
  splitPlacedTerminal (startAvoiding state forbidden parent row x y swapped) forbidden
    (state.freshEndpointAvoiding forbidden) row x y swapped theta ht₀ ht₁

theorem startAndSplit_valid {side : ℝ} {state : State} (h : state.Valid side)
    (htracked : state.SourceTracked) (forbidden : Finset PieceId)
    (parent : PieceId) (hparent : parent ∈ state.active) (row : PrescribedRow)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (hgeometry : (state.rectangles parent).region = AffineBoxes.mapPoint x y swapped '' RowPacking.rowSet row.W row.H)
    (hunused : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ state.active) :
    (startAndSplit state forbidden parent row x y swapped theta ht₀ ht₁).Valid side :=
  splitPlacedTerminal_valid (startAvoiding_valid h htracked forbidden parent hparent row x y swapped hgeometry hunused)
    forbidden _ (start_terminal_active state parent row x y swapped _) row x y swapped theta ht₀ ht₁
    (start_terminal_region state parent row x y swapped _)

theorem startAndSplit_tile_mem_iff (state : State) (forbidden : Finset PieceId)
    (parent : PieceId) (hparent : parent.IsJob) (row : PrescribedRow)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) (n : ℕ) :
    PieceId.tile n ∈ (startAndSplit state forbidden parent row x y swapped theta ht₀ ht₁).active ↔
      PieceId.tile n ∈ state.active ∨ ∃ j : Fin row.demand, row.indices j = n := by
  rw [startAndSplit, splitPlacedTerminal, EndpointOperation.splitAvoiding,
    EndpointOperation.split_tile_mem_iff _ _ (show (PieceId.endpoint _).IsJob by trivial)]
  exact start_tile_mem_iff state parent hparent row x y swapped _ n

end RowOperation

namespace MainRowOperation

def startAndSplit (state : State) (forbidden : Finset PieceId) (row : RowOperation.PrescribedRow)
    (longSide : ℝ) (hfit : row.H ≤ longSide) (x y : ℝ) (swapped : Bool)
    (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) : State :=
  splitPlacedTerminal (startAvoiding state forbidden row longSide hfit x y swapped) forbidden
    (state.freshEndpointAvoiding forbidden) row x y swapped theta ht₀ ht₁

theorem startAndSplit_valid {side : ℝ} {state : State} (h : state.Valid side)
    (htracked : state.SourceTracked) (forbidden : Finset PieceId) (hprimary : PieceId.primary ∈ state.active)
    (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (hgeometry : (state.rectangles .primary).region =
      AffineBoxes.mapPoint x y swapped '' RowPacking.rowSet row.W longSide)
    (hunused : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ state.active) :
    (startAndSplit state forbidden row longSide hfit x y swapped theta ht₀ ht₁).Valid side :=
  splitPlacedTerminal_valid (startAvoiding_valid h htracked forbidden hprimary row longSide hfit x y swapped hgeometry hunused)
    forbidden _ (start_terminal_active state row longSide hfit x y swapped _) row x y swapped theta ht₀ ht₁
    (start_terminal_region state row longSide hfit x y swapped _)

theorem startAndSplit_tile_mem_iff (state : State) (forbidden : Finset PieceId)
    (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) (n : ℕ) :
    PieceId.tile n ∈ (startAndSplit state forbidden row longSide hfit x y swapped theta ht₀ ht₁).active ↔
      PieceId.tile n ∈ state.active ∨ ∃ j : Fin row.demand, row.indices j = n := by
  rw [startAndSplit, splitPlacedTerminal, EndpointOperation.splitAvoiding,
    EndpointOperation.split_tile_mem_iff _ _ (show (PieceId.endpoint _).IsJob by trivial)]
  exact start_tile_mem_iff state row longSide hfit x y swapped _ n

end MainRowOperation


theorem splitPlacedTerminal_sourceTracked {state : State} (h : state.SourceTracked)
    (forbidden : Finset PieceId) (terminalId : ℕ) (row : RowOperation.PrescribedRow)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) :
    (splitPlacedTerminal state forbidden terminalId row x y swapped theta ht₀ ht₁).SourceTracked :=
  EndpointOperation.split_sourceTracked h _ (by intro n; simp) _ _ _ _ _ _ _ _ _ _ _ _

theorem splitPlacedTerminal_jobGeometry {state : State} (h : state.JobGeometry)
    (forbidden : Finset PieceId) (terminalId : ℕ) (row : RowOperation.PrescribedRow)
    (x y : ℝ) (swapped : Bool) (theta : ℝ)
    (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ))
    (hreserve : (1 / 8 : ℝ) * row.H ^ (5 / 4 : ℝ) ≤ row.endpoint)
    (hendpoint : row.endpoint ≤ (1 + Geometry.eta) * row.H) :
    (splitPlacedTerminal state forbidden terminalId row x y swapped theta (by linarith) (by linarith)).JobGeometry := by
  exact EndpointOperation.split_jobGeometry h _ row.H row.endpoint theta row.height_pos row.endpoint_positive.le
    htLower htUpper hreserve hendpoint _ _ swapped _ _ (by omega)

theorem splitPlacedTerminal_event (state : State) (forbidden : Finset PieceId) (terminalId : ℕ)
    (hactive : PieceId.endpoint terminalId ∈ state.active)
    (row : RowOperation.PrescribedRow) (x y : ℝ) (swapped : Bool)
    (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (hgeometry : (state.rectangles (.endpoint terminalId)).region =
      AffineBoxes.mapPoint (RowOperation.terminalOrigin row x y swapped).1
        (RowOperation.terminalOrigin row x y swapped).2 swapped '' RowPacking.box 0 0 row.endpoint row.H) :
    EndpointAccountStep state (splitPlacedTerminal state forbidden terminalId row x y swapped theta ht₀ ht₁) 0 row.H := by
  apply EndpointAccountStep.split state terminalId hactive row.H row.endpoint theta row.height_pos.le
    row.endpoint_positive.le ht₀ ht₁ _ _ swapped _ _ (by omega) _ hgeometry
  intro tag hmem
  have hactive' := Finset.mem_of_mem_erase hmem
  cases tag with
  | false =>
      exact (state.freshEndpointAvoiding_unused (insert (.endpoint terminalId) forbidden) 0).1
        (by simpa only [EndpointOperation.labels, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using hactive')
  | true =>
      apply (state.freshEndpointAvoiding_unused (insert (PieceId.endpoint terminalId) forbidden) 1).1
      simpa only [EndpointOperation.labels, ↓reduceIte] using hactive'

namespace RowOperation

theorem startAndSplit_sourceTracked {state : State} (h : state.SourceTracked)
    (forbidden : Finset PieceId) (parent : PieceId) (hparent : parent.IsJob) (row : PrescribedRow)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) :
    (startAndSplit state forbidden parent row x y swapped theta ht₀ ht₁).SourceTracked :=
  splitPlacedTerminal_sourceTracked (start_sourceTracked h parent hparent.ne_tile row x y swapped _)
    forbidden _ row x y swapped theta ht₀ ht₁

theorem startAndSplit_jobGeometry {state : State} (h : state.JobGeometry)
    (forbidden : Finset PieceId) (parent : PieceId) (row : PrescribedRow)
    (x y : ℝ) (swapped : Bool) (theta : ℝ)
    (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ))
    (hsmall : row.H ≤ 1) (hindices : ∀ j < row.demand, 16 ≤ row.indices j)
    (hadmissible : ∀ j < row.demand, row.indices j ∈ Windows.admissible row.H)
    (hreserve : (1 / 8 : ℝ) * row.H ^ (5 / 4 : ℝ) ≤ row.endpoint)
    (hendpoint : row.endpoint ≤ (1 + Geometry.eta) * row.H) :
    (startAndSplit state forbidden parent row x y swapped theta (by linarith) (by linarith)).JobGeometry :=
  splitPlacedTerminal_jobGeometry
    (start_jobGeometry h parent row x y swapped _ hsmall hindices hadmissible hreserve hendpoint)
    forbidden _ row x y swapped theta htLower htUpper hreserve hendpoint

/-- The atomic operation contributes precisely this one cut height to the
real execution counter; its first row event determines whether it is ordinary. -/
theorem startAndSplit_trace (state : State) (forbidden : Finset PieceId) (parent : PieceId) (row : PrescribedRow)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) (ordinary : ℝ)
    (rowEvent : EndpointAccountStep state (startAvoiding state forbidden parent row x y swapped) ordinary 0) :
    EndpointAccountTrace state (startAndSplit state forbidden parent row x y swapped theta ht₀ ht₁) ordinary row.H := by
  have cutEvent := splitPlacedTerminal_event (startAvoiding state forbidden parent row x y swapped) forbidden _
    (start_terminal_active state parent row x y swapped _) row x y swapped theta ht₀ ht₁
    (start_terminal_region state parent row x y swapped _)
  have trace := EndpointAccountTrace.step (EndpointAccountTrace.step EndpointAccountTrace.initial rowEvent) cutEvent
  simpa only [zero_add, add_zero] using trace

end RowOperation

namespace MainRowOperation

theorem startAndSplit_sourceTracked {state : State} (h : state.SourceTracked)
    (forbidden : Finset PieceId) (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) :
    (startAndSplit state forbidden row longSide hfit x y swapped theta ht₀ ht₁).SourceTracked :=
  splitPlacedTerminal_sourceTracked (start_sourceTracked h row longSide hfit x y swapped _)
    forbidden _ row x y swapped theta ht₀ ht₁

theorem startAndSplit_jobGeometry {state : State} (h : state.JobGeometry)
    (forbidden : Finset PieceId) (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (theta : ℝ)
    (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ))
    (hsmall : row.H ≤ 1) (hindices : ∀ j < row.demand, 16 ≤ row.indices j)
    (hadmissible : ∀ j < row.demand, row.indices j ∈ Windows.admissible row.H)
    (hreserve : (1 / 8 : ℝ) * row.H ^ (5 / 4 : ℝ) ≤ row.endpoint)
    (hendpoint : row.endpoint ≤ (1 + Geometry.eta) * row.H) :
    (startAndSplit state forbidden row longSide hfit x y swapped theta (by linarith) (by linarith)).JobGeometry :=
  splitPlacedTerminal_jobGeometry
    (start_jobGeometry h row longSide hfit x y swapped _ hsmall hindices hadmissible hreserve hendpoint)
    forbidden _ row x y swapped theta htLower htUpper hreserve hendpoint

theorem startAndSplit_trace (state : State) (forbidden : Finset PieceId)
    (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (rowEvent : EndpointAccountStep state (startAvoiding state forbidden row longSide hfit x y swapped) row.H 0) :
    EndpointAccountTrace state (startAndSplit state forbidden row longSide hfit x y swapped theta ht₀ ht₁) row.H row.H := by
  have cutEvent := splitPlacedTerminal_event (startAvoiding state forbidden row longSide hfit x y swapped) forbidden _
    (start_terminal_active state row longSide hfit x y swapped _) row x y swapped theta ht₀ ht₁
    (start_terminal_region state row longSide hfit x y swapped _)
  have trace := EndpointAccountTrace.step (EndpointAccountTrace.step EndpointAccountTrace.initial rowEvent) cutEvent
  simpa only [zero_add, add_zero] using trace

end MainRowOperation

namespace EndpointAccountTrace

theorem trans {first second third : State} {ordinary₁ cut₁ ordinary₂ cut₂ : ℝ}
    (hfirst : EndpointAccountTrace first second ordinary₁ cut₁)
    (hsecond : EndpointAccountTrace second third ordinary₂ cut₂) :
    EndpointAccountTrace first third (ordinary₁ + ordinary₂) (cut₁ + cut₂) := by
  induction hsecond with
  | initial => simpa only [add_zero] using hfirst
  | step trace event ih => simpa only [add_assoc] using EndpointAccountTrace.step ih event

end EndpointAccountTrace

end

end TailPacking.PackingState
