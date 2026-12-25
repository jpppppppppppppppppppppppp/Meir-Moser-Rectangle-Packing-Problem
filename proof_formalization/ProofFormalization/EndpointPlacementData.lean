import ProofFormalization.RowTransactionInterfaces

/-!
# Exact dimensions of the actual endpoint children

The dimensions below are derived from the rectangles written by the split
operation. No hypothesis identifying the children with intended regions is
assumed. Translation and either orientation are included.
-/

namespace TailPacking.PackingState

noncomputable section

namespace Rectangle

theorem long_short_of_canonical_region (r : Rectangle) (W H : ℝ)
    (hH : 0 ≤ H) (horder : H ≤ W) (x y : ℝ) (swapped : Bool)
    (hgeometry : r.region = AffineBoxes.mapPoint x y swapped '' RowPacking.rowSet W H) :
    (r.longSide, r.shortSide) = (W, H) := by
  let localRect : Rectangle := ⟨0, 0, W, H, hH.trans horder, hH⟩
  have hmap : r.region = (localRect.map x y swapped).region := by
    rw [map_region]
    exact hgeometry
  have hd := dimensions_of_region_eq r _ hmap
  have hl : r.longSide = (localRect.map x y swapped).longSide := congrArg₂ max hd.1 hd.2
  have hs : r.shortSide = (localRect.map x y swapped).shortSide := congrArg₂ min hd.1 hd.2
  rw [hl, hs, longSide_map, shortSide_map]
  simp [localRect, longSide, shortSide, max_eq_left horder, min_eq_right horder]

end Rectangle

namespace EndpointOperation

theorem split_children_dimensions (state : State) (parent : PieceId) (H e theta : ℝ)
    (hH : 0 ≤ H) (he : 0 ≤ e) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (x y : ℝ) (swapped : Bool) (leftId rightId : ℕ) (hne : leftId ≠ rightId)
    (hleft : theta * e ≤ H) (hright : (1 - theta) * e ≤ H) :
    let after := split state parent H e theta hH he ht₀ ht₁ x y swapped leftId rightId
    ((after.rectangles (.endpoint leftId)).longSide,
      (after.rectangles (.endpoint leftId)).shortSide) = (H, theta * e) ∧
    ((after.rectangles (.endpoint rightId)).longSide,
      (after.rectangles (.endpoint rightId)).shortSide) = (H, (1 - theta) * e) := by
  exact ⟨Rectangle.long_short_of_canonical_region _ H _ (mul_nonneg ht₀ he) hleft _ _ _
      (split_left_region state parent H e theta hH he ht₀ ht₁ x y swapped leftId rightId hne),
    Rectangle.long_short_of_canonical_region _ H _ (mul_nonneg (sub_nonneg.mpr ht₁) he) hright _ _ _
      (split_right_region state parent H e theta hH he ht₀ ht₁ x y swapped leftId rightId hne)⟩

end EndpointOperation

theorem State.endpoint_lt_freshEndpointAvoiding (state : State) (forbidden : Finset PieceId)
    (id : ℕ) (hmem : PieceId.endpoint id ∈ state.active ∪ forbidden) :
    id < state.freshEndpointAvoiding forbidden := by
  have hbound := Finset.le_sup (f := State.endpointCode) hmem
  change id ≤ (state.active ∪ forbidden).sup State.endpointCode at hbound
  change id < (state.active ∪ forbidden).sup State.endpointCode + 1
  omega

theorem terminalId_lt_childBase (state : State) (forbidden : Finset PieceId) (terminalId : ℕ) :
    terminalId < terminalChildBase state forbidden terminalId := by
  apply state.endpoint_lt_freshEndpointAvoiding
  exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)

theorem splitPlacedTerminal_children_dimensions (state : State) (forbidden : Finset PieceId)
    (terminalId : ℕ) (row : RowOperation.PrescribedRow) (x y : ℝ) (swapped : Bool)
    (theta : ℝ) (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ))
    (hendpoint : row.endpoint ≤ (1 + Geometry.eta) * row.H) :
    let after := splitPlacedTerminal state forbidden terminalId row x y swapped theta (by linarith) (by linarith)
    let base := terminalChildBase state forbidden terminalId
    ((after.rectangles (.endpoint base)).longSide, (after.rectangles (.endpoint base)).shortSide) =
      (row.H, theta * row.endpoint) ∧
    ((after.rectangles (.endpoint (base + 1))).longSide, (after.rectangles (.endpoint (base + 1))).shortSide) =
      (row.H, (1 - theta) * row.endpoint) := by
  have he := row.endpoint_positive.le
  have hH := row.height_pos.le
  have hleft : theta * row.endpoint ≤ row.H := by
    have hm := mul_le_mul_of_nonneg_right htUpper he
    norm_num [Geometry.eta] at hendpoint
    nlinarith
  have hright : (1 - theta) * row.endpoint ≤ row.H := by
    have hm := mul_le_mul_of_nonneg_right htLower he
    norm_num [Geometry.eta] at hendpoint
    nlinarith
  exact EndpointOperation.split_children_dimensions state _ _ _ _ hH he _ _ _ _ swapped
    _ _ (by omega) hleft hright

namespace RowOperation

def childBase (state : State) (forbidden : Finset PieceId) (parent : PieceId)
    (row : PrescribedRow) (x y : ℝ) (swapped : Bool) : ℕ :=
  terminalChildBase (startAvoiding state forbidden parent row x y swapped)
    forbidden (state.freshEndpointAvoiding forbidden)

theorem childBase_unused (state : State) (forbidden : Finset PieceId) (parent : PieceId)
    (row : PrescribedRow) (x y : ℝ) (swapped : Bool) (offset : ℕ) :
    PieceId.endpoint (childBase state forbidden parent row x y swapped + offset) ∉ state.active ∧
      PieceId.endpoint (childBase state forbidden parent row x y swapped + offset) ∉ forbidden := by
  have hbase := terminalId_lt_childBase (startAvoiding state forbidden parent row x y swapped)
    forbidden (state.freshEndpointAvoiding forbidden)
  constructor
  · intro hmem
    have h := state.endpoint_lt_freshEndpointAvoiding forbidden _ (Finset.mem_union_left _ hmem)
    change state.freshEndpointAvoiding forbidden < childBase state forbidden parent row x y swapped at hbase
    omega
  · intro hmem
    have h := state.endpoint_lt_freshEndpointAvoiding forbidden _ (Finset.mem_union_right _ hmem)
    change state.freshEndpointAvoiding forbidden < childBase state forbidden parent row x y swapped at hbase
    omega

theorem startAndSplit_children_dimensions (state : State) (forbidden : Finset PieceId) (parent : PieceId)
    (row : PrescribedRow) (x y : ℝ) (swapped : Bool)
    (theta : ℝ) (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ))
    (hendpoint : row.endpoint ≤ (1 + Geometry.eta) * row.H) :
    let after := startAndSplit state forbidden parent row x y swapped theta (by linarith) (by linarith)
    let base := childBase state forbidden parent row x y swapped
    ((after.rectangles (.endpoint base)).longSide, (after.rectangles (.endpoint base)).shortSide) =
      (row.H, theta * row.endpoint) ∧
    ((after.rectangles (.endpoint (base + 1))).longSide, (after.rectangles (.endpoint (base + 1))).shortSide) =
      (row.H, (1 - theta) * row.endpoint) :=
  splitPlacedTerminal_children_dimensions _ forbidden _ row x y swapped theta htLower htUpper hendpoint

end RowOperation

namespace MainRowOperation

def childBase (state : State) (forbidden : Finset PieceId)
    (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) : ℕ :=
  terminalChildBase (startAvoiding state forbidden row longSide hfit x y swapped)
    forbidden (state.freshEndpointAvoiding forbidden)

theorem childBase_unused (state : State) (forbidden : Finset PieceId)
    (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (offset : ℕ) :
    PieceId.endpoint (childBase state forbidden row longSide hfit x y swapped + offset) ∉ state.active ∧
      PieceId.endpoint (childBase state forbidden row longSide hfit x y swapped + offset) ∉ forbidden := by
  have hbase := terminalId_lt_childBase (startAvoiding state forbidden row longSide hfit x y swapped)
    forbidden (state.freshEndpointAvoiding forbidden)
  constructor
  · intro hmem
    have h := state.endpoint_lt_freshEndpointAvoiding forbidden _ (Finset.mem_union_left _ hmem)
    change state.freshEndpointAvoiding forbidden < childBase state forbidden row longSide hfit x y swapped at hbase
    omega
  · intro hmem
    have h := state.endpoint_lt_freshEndpointAvoiding forbidden _ (Finset.mem_union_right _ hmem)
    change state.freshEndpointAvoiding forbidden < childBase state forbidden row longSide hfit x y swapped at hbase
    omega

theorem startAndSplit_children_dimensions (state : State) (forbidden : Finset PieceId)
    (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool)
    (theta : ℝ) (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ))
    (hendpoint : row.endpoint ≤ (1 + Geometry.eta) * row.H) :
    let after := startAndSplit state forbidden row longSide hfit x y swapped theta (by linarith) (by linarith)
    let base := childBase state forbidden row longSide hfit x y swapped
    ((after.rectangles (.endpoint base)).longSide, (after.rectangles (.endpoint base)).shortSide) =
      (row.H, theta * row.endpoint) ∧
    ((after.rectangles (.endpoint (base + 1))).longSide, (after.rectangles (.endpoint (base + 1))).shortSide) =
      (row.H, (1 - theta) * row.endpoint) :=
  splitPlacedTerminal_children_dimensions _ forbidden _ row x y swapped theta htLower htUpper hendpoint

end MainRowOperation

theorem endpoint_child_short_bounds (e theta : ℝ) (he : 0 ≤ e)
    (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ)) :
    theta * e ≤ (2 / 3 : ℝ) * e ∧ (1 - theta) * e ≤ (2 / 3 : ℝ) * e := by
  constructor <;> apply mul_le_mul_of_nonneg_right _ he <;> linarith

end

end TailPacking.PackingState
