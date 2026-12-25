import ProofFormalization.RowTransactions

/-!
# Canonical orientations of actual stored rectangles

Every actual rectangle admits both long-side-first and short-side-first
canonical coordinates, including squares and zero-width boundary cases.
-/

namespace TailPacking.PackingState.Rectangle

noncomputable section

def longOrientation (r : Rectangle) : Bool := decide (r.width < r.height)
def shortOrientation (r : Rectangle) : Bool := !r.longOrientation

theorem region_eq_long_rowSet (r : Rectangle) :
    r.region = AffineBoxes.mapPoint r.x r.y r.longOrientation '' RowPacking.rowSet r.longSide r.shortSide := by
  rw [AffineBoxes.image_rowSet]
  by_cases horder : r.width < r.height
  · simp [longOrientation, horder, longSide, shortSide, max_eq_right horder.le, min_eq_left horder.le, region]
  · have hle := le_of_not_gt horder
    simp [longOrientation, horder, longSide, shortSide, max_eq_left hle, min_eq_right hle, region]

theorem region_eq_short_rowSet (r : Rectangle) :
    r.region = AffineBoxes.mapPoint r.x r.y r.shortOrientation '' RowPacking.rowSet r.shortSide r.longSide := by
  rw [AffineBoxes.image_rowSet]
  by_cases horder : r.width < r.height
  · simp [shortOrientation, longOrientation, horder, longSide, shortSide,
      max_eq_right horder.le, min_eq_left horder.le, region]
  · have hle := le_of_not_gt horder
    simp [shortOrientation, longOrientation, horder, longSide, shortSide,
      max_eq_left hle, min_eq_right hle, region]

theorem naturalJob_canonical_parameters (r : Rectangle) (h : r.NaturalJob) :
    0 < r.shortSide ∧ r.shortSide ≤ r.longSide ∧ r.longSide ≤ 16 * r.shortSide ^ (4 / 5 : ℝ) :=
  ⟨h.1, min_le_max, h.2⟩

/-- Registry dimension equalities now recover the actual parent geometry;
no additional coordinate witness needs to be postulated by the protocol. -/
theorem inherited_parent_geometry (r : Rectangle) (row : RowOperation.PrescribedRow)
    (hwidth : row.W = r.longSide) (hheight : row.H = r.shortSide) :
    r.region = AffineBoxes.mapPoint r.x r.y r.longOrientation '' RowPacking.rowSet row.W row.H := by
  rw [hwidth, hheight]
  exact r.region_eq_long_rowSet

/-- For the primary reservoir, the row spans the shorter side while the
remaining reservoir depth is the longer side. -/
theorem primary_parent_geometry (r : Rectangle) (row : RowOperation.PrescribedRow)
    (hwidth : row.W = r.shortSide) :
    r.region = AffineBoxes.mapPoint r.x r.y r.shortOrientation '' RowPacking.rowSet row.W r.longSide := by
  rw [hwidth]
  exact r.region_eq_short_rowSet

end

end TailPacking.PackingState.Rectangle
