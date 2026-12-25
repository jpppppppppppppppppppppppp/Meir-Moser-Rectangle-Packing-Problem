import ProofFormalization.Geometry
import ProofFormalization.Regions
import ProofFormalization.Windows

/-!
# Closed planar rows and their actual gap decomposition

The rowOffset coordinates below construct the placements of a prescribed finite
family of tiles.  The decomposition is an equality of sets in `ℝ × ℝ`, not an
assumed area ledger.  Boundary contacts are retained throughout.
-/

namespace TailPacking.RowPacking

open Set MeasureTheory

noncomputable section

def box (x y width height : ℝ) : Set (ℝ × ℝ) :=
  Icc x (x + width) ×ˢ Icc y (y + height)

def rowSet (W H : ℝ) : Set (ℝ × ℝ) := box 0 0 W H

def rowOffset (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, a j

def tileSet (a b : ℕ → ℝ) (H : ℝ) (j : ℕ) : Set (ℝ × ℝ) :=
  box (rowOffset a j) (H - b j) (a j) (b j)

def gapSet (a b : ℕ → ℝ) (H : ℝ) (j : ℕ) : Set (ℝ × ℝ) :=
  box (rowOffset a j) 0 (a j) (H - b j)

def endpointSet (a : ℕ → ℝ) (W H : ℝ) (k : ℕ) : Set (ℝ × ℝ) :=
  box (rowOffset a k) 0 (W - rowOffset a k) H

theorem prefix_zero (a : ℕ → ℝ) : rowOffset a 0 = 0 := by simp [rowOffset]

theorem prefix_succ (a : ℕ → ℝ) (n : ℕ) : rowOffset a (n + 1) = rowOffset a n + a n := by
  exact Finset.sum_range_succ a n

theorem prefix_nonnegative (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (n : ℕ) :
    0 ≤ rowOffset a n := Finset.sum_nonneg (fun j _ => ha j)

theorem prefix_monotone (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) : Monotone (rowOffset a) := by
  intro i j hij
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) (fun n _ _ => ha n)

theorem column_right_le {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) {i j : ℕ} (hij : i < j) :
    rowOffset a i + a i ≤ rowOffset a j := by
  rw [← prefix_succ]
  exact prefix_monotone a ha (by omega)

theorem interior_box (x y width height : ℝ) :
    interior (box x y width height) = Ioo x (x + width) ×ˢ Ioo y (y + height) := by
  simp only [box, interior_prod_eq, interior_Icc]

theorem boxes_disjoint_of_horizontal {x y w h x' y' w' h' : ℝ}
    (hsep : x + w ≤ x') :
    Disjoint (interior (box x y w h)) (interior (box x' y' w' h')) := by
  rw [interior_box, interior_box]
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have hleft := hz.1.2
  have hright := hz'.1.1
  linarith

theorem boxes_disjoint_of_vertical {x y w h x' y' w' h' : ℝ}
    (hsep : y + h ≤ y') :
    Disjoint (interior (box x y w h)) (interior (box x' y' w' h')) := by
  rw [interior_box, interior_box]
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have hleft := hz.2.2
  have hright := hz'.2.1
  linarith

/-- The top-aligned tile and the principal gap below it exactly partition its
closed column, sharing the horizontal boundary at height `H - b j`. -/
theorem column_decomposition (a b : ℕ → ℝ) (H : ℝ) (j : ℕ)
    (hb : 0 ≤ b j) (hbH : b j ≤ H) :
    box (rowOffset a j) 0 (a j) H = tileSet a b H j ∪ gapSet a b H j := by
  ext z
  simp only [box, tileSet, gapSet, Set.mem_prod, Set.mem_Icc, Set.mem_union]
  constructor
  · rintro ⟨hx, hy⟩
    by_cases hcut : H - b j ≤ z.2
    · left
      exact ⟨hx, hcut, by linarith [hy.2]⟩
    · right
      exact ⟨hx, by linarith [hy.1], by linarith⟩
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact ⟨hx, by linarith [hy.1], by linarith [hy.2]⟩
    · exact ⟨hx, by linarith [hy.1], by linarith [hy.2]⟩

/-- A point strictly before the final column edge lies in one of the finite
columns. The final edge itself is assigned to the endpoint rectangle. -/
theorem exists_column {a : ℕ → ℝ} {k : ℕ} {x : ℝ}
    (hx0 : 0 ≤ x) (hx : x < rowOffset a k) :
    ∃ j, j < k ∧ rowOffset a j ≤ x ∧ x ≤ rowOffset a j + a j := by
  induction k with
  | zero => simp only [prefix_zero] at hx; linarith
  | succ k ih =>
      by_cases hbefore : x < rowOffset a k
      · obtain ⟨j, hj, hleft, hright⟩ := ih hbefore
        exact ⟨j, by omega, hleft, hright⟩
      · exact ⟨k, by omega, le_of_not_gt hbefore, by simpa only [prefix_succ] using hx.le⟩

/-- Exact closed-set decomposition of a full-height row. The endpoint remains
part of the decomposition even when its width is zero or there are no tiles. -/
theorem row_decomposition (a b : ℕ → ℝ) (W H : ℝ) (k : ℕ)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j < k, 0 ≤ b j)
    (hbH : ∀ j < k, b j ≤ H) (hW : rowOffset a k ≤ W) :
    rowSet W H = (⋃ j : Fin k, tileSet a b H j ∪ gapSet a b H j) ∪ endpointSet a W H k := by
  ext z
  constructor
  · intro hz
    have hx : 0 ≤ z.1 ∧ z.1 ≤ W := by simpa only [rowSet, box, zero_add] using hz.1
    have hy : 0 ≤ z.2 ∧ z.2 ≤ H := by simpa only [rowSet, box, zero_add] using hz.2
    by_cases hbefore : z.1 < rowOffset a k
    · obtain ⟨j, hj, hleft, hright⟩ := exists_column hx.1 hbefore
      left
      apply mem_iUnion.mpr
      refine ⟨⟨j, hj⟩, ?_⟩
      rw [← column_decomposition a b H j (hb j hj) (hbH j hj)]
      exact ⟨⟨hleft, hright⟩, by simpa using hy⟩
    · right
      exact ⟨⟨le_of_not_gt hbefore, by simpa using hx.2⟩, by simpa using hy⟩
  · rintro (hz | hz)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hz
      rw [← column_decomposition a b H j (hb j j.isLt) (hbH j j.isLt)] at hj
      have hleft := prefix_nonnegative a ha j
      have hright := (column_right_le ha j.isLt).trans hW
      exact ⟨⟨by simpa using hleft.trans hj.1.1, by simpa using hj.1.2.trans hright⟩, hj.2⟩
    · have hleft := prefix_nonnegative a ha k
      exact ⟨⟨by simpa using hleft.trans hz.1.1, by simpa using hz.1.2⟩, hz.2⟩

/-- All pieces of the decomposition, including principal gaps and the
endpoint, have pairwise disjoint interiors. `false` denotes the principal gap
and `true` denotes the actual tile in a column. -/
def pieceSet (a b : ℕ → ℝ) (W H : ℝ) (k : ℕ) : (Fin k × Bool) ⊕ Unit → Set (ℝ × ℝ)
  | Sum.inl (j, true) => tileSet a b H j
  | Sum.inl (j, false) => gapSet a b H j
  | Sum.inr _ => endpointSet a W H k

theorem column_piece_separated {a b : ℕ → ℝ} {H : ℝ}
    (ha : ∀ j, 0 ≤ a j) {i j : ℕ} (hij : i < j) (leftTile rightTile : Bool) :
    Disjoint
      (interior (if leftTile then tileSet a b H i else gapSet a b H i))
      (interior (if rightTile then tileSet a b H j else gapSet a b H j)) := by
  cases leftTile <;> cases rightTile <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact boxes_disjoint_of_horizontal (column_right_le ha hij)

theorem row_piece_interiors_pairwise (a b : ℕ → ℝ) (W H : ℝ) (k : ℕ)
    (ha : ∀ j, 0 ≤ a j) :
    Pairwise (fun i j => Disjoint (interior (pieceSet a b W H k i))
      (interior (pieceSet a b W H k j))) := by
  intro i j hij
  cases i with
  | inl i =>
      rcases i with ⟨i, ti⟩
      cases j with
      | inl j =>
          rcases j with ⟨j, tj⟩
          by_cases hidx : i = j
          · subst j
            cases ti <;> cases tj <;> simp only [pieceSet] at *
            · exact False.elim (hij rfl)
            · exact boxes_disjoint_of_vertical (by simp)
            · exact (boxes_disjoint_of_vertical (by simp)).symm
            · exact False.elim (hij rfl)
          · rcases lt_or_gt_of_ne hidx with hlt | hgt
            · have hsep := column_piece_separated (b := b) (H := H) ha hlt ti tj
              cases ti <;> cases tj <;> simpa only [pieceSet, Bool.false_eq_true, ↓reduceIte] using hsep
            · have hsep := (column_piece_separated (b := b) (H := H) ha hgt tj ti).symm
              cases ti <;> cases tj <;> simpa only [pieceSet, Bool.false_eq_true, ↓reduceIte] using hsep
      | inr u =>
          cases ti <;> exact boxes_disjoint_of_horizontal (column_right_le ha i.isLt)
  | inr u =>
      cases j with
      | inl j =>
          rcases j with ⟨j, tj⟩
          cases tj <;> exact (boxes_disjoint_of_horizontal (column_right_le ha j.isLt)).symm
      | inr v => exact False.elim (hij (by cases u; cases v; rfl))

theorem volume_box (x y width height : ℝ) (hw : 0 ≤ width) :
    volume (box x y width height) = ENNReal.ofReal (width * height) := by
  rw [box, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    Real.volume_Icc, add_sub_cancel_left, add_sub_cancel_left,
    ← ENNReal.ofReal_mul hw]

/-- Exact real-valued area sum of the explicitly constructed row pieces. -/
theorem row_area_identity (a b : ℕ → ℝ) (W H : ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range k, a j * b j) +
      (∑ j ∈ Finset.range k, a j * (H - b j)) + (W - rowOffset a k) * H = W * H := by
  rw [← Finset.sum_add_distrib]
  have hsum : (∑ j ∈ Finset.range k, (a j * b j + a j * (H - b j))) =
      rowOffset a k * H := by
    unfold rowOffset
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hsum]
  ring

/-- Lebesgue-measure accounting for the actual planar decomposition. Together
with `row_decomposition` and `row_piece_interiors_pairwise`, this is the
geometric row-ledger identity, including its boundary cases. -/
theorem row_volume_identity (a b : ℕ → ℝ) (W H : ℝ) (k : ℕ)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j < k, 0 ≤ b j)
    (hbH : ∀ j < k, b j ≤ H) (hH : 0 ≤ H) (hW : rowOffset a k ≤ W) :
    volume (rowSet W H) =
      (∑ j ∈ Finset.range k, volume (tileSet a b H j)) +
      (∑ j ∈ Finset.range k, volume (gapSet a b H j)) + volume (endpointSet a W H k) := by
  have hW₀ : 0 ≤ W := (prefix_nonnegative a ha k).trans hW
  have he : 0 ≤ W - rowOffset a k := sub_nonneg.mpr hW
  have htNonneg : ∀ j ∈ Finset.range k, 0 ≤ a j * b j :=
    fun j hj => mul_nonneg (ha j) (hb j (Finset.mem_range.mp hj))
  have hgNonneg : ∀ j ∈ Finset.range k, 0 ≤ a j * (H - b j) :=
    fun j hj => mul_nonneg (ha j) (sub_nonneg.mpr (hbH j (Finset.mem_range.mp hj)))
  have htSum := Finset.sum_nonneg htNonneg
  have hgSum := Finset.sum_nonneg hgNonneg
  have hvt : (∑ j ∈ Finset.range k, volume (tileSet a b H j)) =
      ENNReal.ofReal (∑ j ∈ Finset.range k, a j * b j) := by
    rw [ENNReal.ofReal_sum_of_nonneg htNonneg]
    exact Finset.sum_congr rfl (fun j _ => volume_box _ _ _ _ (ha j))
  have hvg : (∑ j ∈ Finset.range k, volume (gapSet a b H j)) =
      ENNReal.ofReal (∑ j ∈ Finset.range k, a j * (H - b j)) := by
    rw [ENNReal.ofReal_sum_of_nonneg hgNonneg]
    exact Finset.sum_congr rfl (fun j _ => volume_box _ _ _ _ (ha j))
  rw [hvt, hvg, endpointSet, volume_box _ _ _ _ he,
    ← ENNReal.ofReal_add htSum hgSum,
    ← ENNReal.ofReal_add (add_nonneg htSum hgSum) (mul_nonneg he hH), row_area_identity,
    rowSet, volume_box _ _ _ _ hW₀]

/-- Coordinates of the actual original rectangle `R_(indices j)`, top aligned
inside its column. The original integer indices need not be consecutive. -/
def rowPlacement (indices : ℕ → ℕ) (H : ℝ) (j : ℕ) : Placement :=
  (rowOffset (fun i => tileWidth (indices i) false) j,
    H - tileHeight (indices j) false, false)

theorem row_rectangleSet_eq (indices : ℕ → ℕ) (H : ℝ) (j : ℕ) :
    rectangleSet (indices j) (rowPlacement indices H j) =
      tileSet (fun i => tileWidth (indices i) false) (fun i => tileHeight (indices i) false) H j := rfl

/-- The explicit coordinate construction packs the prescribed finite indexed
family into the row. This connects the set decomposition to the project's
original rectangle and separation definitions. -/
theorem prescribed_row_packing (indices : ℕ → ℕ) (W H : ℝ) (k : ℕ)
    (hindices : ∀ j < k, 0 < indices j)
    (hheights : ∀ j < k, tileHeight (indices j) false ≤ H)
    (hwidth : rowOffset (fun j => tileWidth (indices j) false) k ≤ W) :
    (∀ j < k, rectangleSet (indices j) (rowPlacement indices H j) ⊆ rowSet W H) ∧
      ∀ i < k, ∀ j < k, i ≠ j →
        Separated (indices i) (indices j) (rowPlacement indices H i) (rowPlacement indices H j) := by
  let a := fun i => tileWidth (indices i) false
  let b := fun i => tileHeight (indices i) false
  have ha : ∀ i, 0 ≤ a i := fun i => tileWidth_nonneg _ _
  have hdecomp := row_decomposition a b W H k ha
    (fun i _ => tileHeight_nonneg _ _) hheights hwidth
  constructor
  · intro j hj z hz
    rw [hdecomp]
    left
    apply mem_iUnion.mpr
    exact ⟨⟨j, hj⟩, Or.inl ((row_rectangleSet_eq indices H j) ▸ hz)⟩
  · intro i hi j hj hij
    apply (separated_iff_disjoint_interiors _ _ (hindices i hi) (hindices j hj) _ _).mpr
    rw [row_rectangleSet_eq, row_rectangleSet_eq]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact boxes_disjoint_of_horizontal (column_right_le ha hlt)
    · exact (boxes_disjoint_of_horizontal (column_right_le ha hgt)).symm

/-- A global index-to-placement map can be assembled from the row coordinates
when its selected source indices are distinct. Unselected indices are merely
assigned a default coordinate; no packing claim is made about those indices. -/
theorem distinct_row_placement_map (indices : ℕ → ℕ) (H : ℝ) (k : ℕ)
    (hinjective : Set.InjOn indices (Set.Iio k)) :
    ∃ f : ℕ → Placement, ∀ j < k, f (indices j) = rowPlacement indices H j := by
  classical
  let f : ℕ → Placement := fun n =>
    if h : ∃ j, j < k ∧ indices j = n then
      rowPlacement indices H h.choose
    else (0, 0, false)
  refine ⟨f, ?_⟩
  intro j hj
  have hex : ∃ i, i < k ∧ indices i = indices j := ⟨j, hj, rfl⟩
  simp only [f, dif_pos hex]
  have heq : hex.choose = j := hinjective hex.choose_spec.1 hj hex.choose_spec.2
  rw [heq]

/-- The paper's floor demand implies the actual full-row construction has the
specified positive endpoint reserve. -/
theorem floor_row_endpoint_bounds (indices : ℕ → ℕ) (W reserve minWidth maxWidth : ℝ)
    (ha : 0 < maxWidth) (hWr : 0 ≤ W - reserve)
    (hmin : ∀ j < Geometry.rowDemand W reserve maxWidth,
      minWidth ≤ tileWidth (indices j) false)
    (hmax : ∀ j < Geometry.rowDemand W reserve maxWidth,
      tileWidth (indices j) false ≤ maxWidth) :
    reserve ≤ W - rowOffset (fun j => tileWidth (indices j) false)
      (Geometry.rowDemand W reserve maxWidth) ∧
    W - rowOffset (fun j => tileWidth (indices j) false)
      (Geometry.rowDemand W reserve maxWidth) <
      reserve + maxWidth + (Geometry.rowDemand W reserve maxWidth : ℝ) * (maxWidth - minWidth) := by
  have hbounds := Geometry.row_endpoint_bounds ha hWr
    (fun j => tileWidth (indices j) false) (fun j => hmin j j.isLt) (fun j => hmax j j.isLt)
  have hsum : (∑ j : Fin (Geometry.rowDemand W reserve maxWidth), tileWidth (indices j) false) =
      rowOffset (fun j => tileWidth (indices j) false) (Geometry.rowDemand W reserve maxWidth) :=
    Fin.sum_univ_eq_sum_range (fun j => tileWidth (indices j) false) _
  rw [hsum] at hbounds
  exact hbounds

/-- Actual horizontal splitting of a closed rectangle, including zero-width
pieces. The overlap is confined to their common boundary. -/
theorem box_horizontal_split (x y w₁ w₂ H : ℝ) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    box x y (w₁ + w₂) H = box x y w₁ H ∪ box (x + w₁) y w₂ H := by
  ext z
  simp only [box, Set.mem_union, Set.mem_prod, Set.mem_Icc]
  constructor
  · rintro ⟨hx, hy⟩
    by_cases hcut : z.1 ≤ x + w₁
    · exact Or.inl ⟨⟨hx.1, hcut⟩, hy⟩
    · exact Or.inr ⟨⟨by linarith, by linarith [hx.2]⟩, hy⟩
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact ⟨⟨hx.1, by linarith [hx.2]⟩, hy⟩
    · exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hy⟩

theorem endpoint_split_geometry (x y H e theta : ℝ)
    (he : 0 ≤ e) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) :
    box x y e H = box x y (theta * e) H ∪ box (x + theta * e) y ((1 - theta) * e) H ∧
      Disjoint (interior (box x y (theta * e) H))
        (interior (box (x + theta * e) y ((1 - theta) * e) H)) := by
  constructor
  · have hsplit := box_horizontal_split x y (theta * e) ((1 - theta) * e) H
      (mul_nonneg ht₀ he) (mul_nonneg (sub_nonneg.mpr ht₁) he)
    have hsum : theta * e + (1 - theta) * e = e := by ring
    simpa only [hsum] using hsplit
  · exact boxes_disjoint_of_horizontal le_rfl

theorem sixteen_rpow_five_fourths : (16 : ℝ) ^ (5 / 4 : ℝ) = 32 := by
  calc
    (16 : ℝ) ^ (5 / 4 : ℝ) = ((2 : ℝ) ^ (4 : ℝ)) ^ (5 / 4 : ℝ) := by norm_num
    _ = (2 : ℝ) ^ ((4 : ℝ) * (5 / 4 : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
    _ = 32 := by norm_num

/-- The endpoint reserve gives the exact natural-width constant `C = 16`.
The numerical slack is `24 < 16^(5/4) = 32`. -/
theorem natural_width_from_reserve {H h : ℝ} (hH : 0 ≤ H) (hh : 0 ≤ h)
    (hreserve : H ^ (5 / 4 : ℝ) ≤ 24 * h) : H ≤ 16 * h ^ (4 / 5 : ℝ) := by
  apply (Real.rpow_le_rpow_iff hH (mul_nonneg (by norm_num) (Real.rpow_nonneg hh _))
    (by norm_num : (0 : ℝ) < 5 / 4)).mp
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hh _), sixteen_rpow_five_fourths,
    ← Real.rpow_mul hh]
  norm_num
  linarith

/-- All local geometric invariants of both endpoint children, including the
positive reserve and real-power natural-width cap, follow from the row's
actual remainder bound. The children have long side `H`. -/
theorem endpoint_natural_width_closure {H e theta : ℝ}
    (hH : 0 < H) (hreserve : (1 / 8 : ℝ) * H ^ (5 / 4 : ℝ) ≤ e)
    (heH : e ≤ (1 + Geometry.eta) * H)
    (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ)) :
    (0 < theta * e ∧ theta * e < (3 / 4 : ℝ) * H ∧ H ≤ 16 * (theta * e) ^ (4 / 5 : ℝ)) ∧
    (0 < (1 - theta) * e ∧ (1 - theta) * e < (3 / 4 : ℝ) * H ∧
      H ≤ 16 * ((1 - theta) * e) ^ (4 / 5 : ℝ)) := by
  have hp : 0 < H ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos hH _
  have hr : 0 ≤ (1 / 8 : ℝ) * H ^ (5 / 4 : ℝ) := by positivity
  have he : 0 ≤ e := hr.trans hreserve
  obtain ⟨h₁nonneg, h₂nonneg, h₁upper, h₂upper⟩ :=
    Geometry.endpoint_child_heights hH he heH htLower htUpper
  obtain ⟨h₁reserve, h₂reserve⟩ := Geometry.endpoint_child_reserve hr hreserve htLower htUpper
  have hc₁ := natural_width_from_reserve hH.le h₁nonneg (by linarith :
    H ^ (5 / 4 : ℝ) ≤ 24 * (theta * e))
  have hc₂ := natural_width_from_reserve hH.le h₂nonneg (by linarith :
    H ^ (5 / 4 : ℝ) ≤ 24 * ((1 - theta) * e))
  exact ⟨⟨by linarith, by linarith, hc₁⟩, ⟨by linarith, h₂upper, hc₂⟩⟩

theorem sixteen_rpow_neg_quarter : (16 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / 2 := by
  calc
    (16 : ℝ) ^ (-(1 / 4 : ℝ)) = ((2 : ℝ) ^ (4 : ℝ)) ^ (-(1 / 4 : ℝ)) := by norm_num
    _ = (2 : ℝ) ^ ((4 : ℝ) * (-(1 / 4 : ℝ))) := (Real.rpow_mul (by norm_num) _ _).symm
    _ = 1 / 2 := by norm_num

/-- An explicit sufficient index threshold makes a principal gap's height
smaller than its width. This closes the principal-job aspect convention. -/
theorem principal_gap_shorter_than_width {n : ℕ} (hn : 16 ≤ n) {g : ℝ}
    (hg : g ≤ (11 / 10 : ℝ) * (n : ℝ) ^ (-(5 / 4 : ℝ))) : g < 1 / (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hquarter := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 16) hn16
    (by norm_num : -(1 / 4 : ℝ) ≤ 0)
  rw [sixteen_rpow_neg_quarter] at hquarter
  have hsplit : (n : ℝ) ^ (-(5 / 4 : ℝ)) =
      (1 / (n : ℝ)) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hn0]
    norm_num
  rw [hsplit] at hg
  have hrecip : 0 < 1 / (n : ℝ) := one_div_pos.mpr hn0
  have hproduct := mul_le_mul_of_nonneg_left hquarter hrecip.le
  nlinarith

/-- The complete natural-width invariant for a principal gap, from the exact
admissible profile and the explicit index threshold. -/
theorem principal_natural_width_closure {n : ℕ} (hn : 16 ≤ n) {g : ℝ}
    (hlower : (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤ g)
    (hupper : g ≤ (11 / 10 : ℝ) * (n : ℝ) ^ (-(5 / 4 : ℝ))) :
    0 < g ∧ g < 1 / (n : ℝ) ∧ 1 / (n : ℝ) ≤ 16 * g ^ (4 / 5 : ℝ) := by
  have hpositive := Windows.principal_gap_positive (show 1 ≤ n by omega) hlower
  have hcap := Windows.principal_width_cap (show 1 ≤ n by omega) hlower
  refine ⟨hpositive, principal_gap_shorter_than_width hn hupper, ?_⟩
  have hp := Real.rpow_nonneg hpositive.le (4 / 5 : ℝ)
  linarith

/-- A materialized row records original tile indices, exact floor demand and
the local width/height estimates supplied by admissibility. Its endpoint is
computed from those actual widths; no contraction or tree-budget condition
is a field of this structure. -/
structure ProcessedRow where
  W : ℝ
  H : ℝ
  maxWidth : ℝ
  indices : ℕ → ℕ
  height_pos : 0 < H
  width_order : H ≤ W
  maxWidth_pos : 0 < maxWidth
  maxWidth_bound : maxWidth ≤ H - (1 / 8 : ℝ) * H ^ (5 / 4 : ℝ)
  index_pos : ∀ j < Geometry.rowDemand W ((1 / 8 : ℝ) * H ^ (5 / 4 : ℝ)) maxWidth,
    0 < indices j
  indices_distinct : Set.InjOn indices
    (Set.Iio (Geometry.rowDemand W ((1 / 8 : ℝ) * H ^ (5 / 4 : ℝ)) maxWidth))
  tile_width_lower : ∀ j < Geometry.rowDemand W ((1 / 8 : ℝ) * H ^ (5 / 4 : ℝ)) maxWidth,
    (1 - Geometry.eta) * H ≤ tileWidth (indices j) false
  tile_width_upper : ∀ j < Geometry.rowDemand W ((1 / 8 : ℝ) * H ^ (5 / 4 : ℝ)) maxWidth,
    tileWidth (indices j) false ≤ maxWidth
  tile_height_upper : ∀ j < Geometry.rowDemand W ((1 / 8 : ℝ) * H ^ (5 / 4 : ℝ)) maxWidth,
    tileHeight (indices j) false ≤ H
  endpoint_small : W - rowOffset (fun j => tileWidth (indices j) false)
    (Geometry.rowDemand W ((1 / 8 : ℝ) * H ^ (5 / 4 : ℝ)) maxWidth) ≤ (1 + Geometry.eta) * H

namespace ProcessedRow

def demand (row : ProcessedRow) : ℕ :=
  Geometry.rowDemand row.W ((1 / 8 : ℝ) * row.H ^ (5 / 4 : ℝ)) row.maxWidth

def endpoint (row : ProcessedRow) : ℝ :=
  row.W - rowOffset (fun j => tileWidth (row.indices j) false) row.demand

theorem reserve_nonnegative (row : ProcessedRow) : 0 ≤ (1 / 8 : ℝ) * row.H ^ (5 / 4 : ℝ) := by
  exact mul_nonneg (by norm_num) (Real.rpow_nonneg row.height_pos.le _)

theorem reserve_fits (row : ProcessedRow) :
    0 ≤ row.W - (1 / 8 : ℝ) * row.H ^ (5 / 4 : ℝ) := by
  have h₁ := row.maxWidth_pos
  have h₂ := row.maxWidth_bound
  have h₃ := row.width_order
  linarith

theorem endpoint_reserve (row : ProcessedRow) :
    (1 / 8 : ℝ) * row.H ^ (5 / 4 : ℝ) ≤ row.endpoint := by
  exact (floor_row_endpoint_bounds row.indices row.W _ ((1 - Geometry.eta) * row.H)
    row.maxWidth row.maxWidth_pos row.reserve_fits row.tile_width_lower row.tile_width_upper).1

theorem endpoint_positive (row : ProcessedRow) : 0 < row.endpoint := by
  have hp := Real.rpow_pos_of_pos row.height_pos (5 / 4 : ℝ)
  linarith [row.endpoint_reserve]

theorem demand_at_least_of_ratio (row : ProcessedRow) (n : ℕ)
    (hn : (n : ℝ) * row.H ≤ row.W) : n ≤ row.demand :=
  Geometry.row_demand_at_least_of_ratio row.height_pos row.width_order row.reserve_nonnegative
    row.maxWidth_pos row.maxWidth_bound n hn

/-- Width removal follows from the actual finite collection of tile widths,
rather than being imposed as a field of the row. -/
theorem endpoint_le_after_removal (row : ProcessedRow) (n : ℕ)
    (hn : (n : ℝ) * row.H ≤ row.W) :
    row.endpoint ≤ row.W - (n : ℝ) * (1 - Geometry.eta) * row.H := by
  have hcount := row.demand_at_least_of_ratio n hn
  have hcountReal : (n : ℝ) ≤ row.demand := by exact_mod_cast hcount
  have hwidth : 0 ≤ (1 - Geometry.eta) * row.H := by
    have hp := row.height_pos
    dsimp [Geometry.eta]
    positivity
  have hsum : (row.demand : ℝ) * ((1 - Geometry.eta) * row.H) ≤
      rowOffset (fun j => tileWidth (row.indices j) false) row.demand := by
    calc
      _ = ∑ _ ∈ Finset.range row.demand, ((1 - Geometry.eta) * row.H) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun j hj => row.tile_width_lower j (Finset.mem_range.mp hj))
  have hmul := mul_le_mul_of_nonneg_right hcountReal hwidth
  dsimp [endpoint]
  nlinarith

/-- A processed row genuinely yields positions for its original distinct
indices inside its rectangular parent, with the project's separation test. -/
theorem has_actual_packing (row : ProcessedRow) :
    ∃ f : ℕ → Placement,
      (∀ j < row.demand, rectangleSet (row.indices j) (f (row.indices j)) ⊆ rowSet row.W row.H) ∧
      ∀ i < row.demand, ∀ j < row.demand, i ≠ j →
        Separated (row.indices i) (row.indices j) (f (row.indices i)) (f (row.indices j)) := by
  obtain ⟨f, hf⟩ := distinct_row_placement_map row.indices row.H row.demand row.indices_distinct
  have hwidth : rowOffset (fun j => tileWidth (row.indices j) false) row.demand ≤ row.W := by
    have he := row.endpoint_positive
    dsimp [endpoint] at he
    linarith
  obtain ⟨hcontain, hsep⟩ := prescribed_row_packing row.indices row.W row.H row.demand
    row.index_pos row.tile_height_upper hwidth
  refine ⟨f, ?_, ?_⟩
  · intro j hj
    rw [hf j hj]
    exact hcontain j hj
  · intro i hi j hj hij
    rw [hf i hi, hf j hj]
    exact hsep i hi j hj hij

end ProcessedRow

/-- A finite history distinguishes waiting endpoint rectangles from rows that
have actually been processed. A processed node stores its original tiles and
computed remainder, together with the two geometric endpoint descendants. -/
inductive EndpointHistory where
  | waiting (W H : ℝ)
  | processed (row : ProcessedRow) (theta : ℝ) (left right : EndpointHistory)

namespace EndpointHistory

def width : EndpointHistory → ℝ
  | waiting W _ => W
  | processed row _ _ _ => row.W

def height : EndpointHistory → ℝ
  | waiting _ H => H
  | processed row _ _ _ => row.H

def childrenHeight : EndpointHistory → ℝ
  | waiting _ _ => 0
  | processed _ _ left right => height left + height right

/-- Validity specifies the actual split dimensions and local row inputs.
It contains no one-generation or two-generation contraction hypothesis. -/
def Valid : EndpointHistory → Prop
  | waiting W H => 0 < H ∧ H ≤ W
  | processed row theta left right =>
      (1 / 3 : ℝ) ≤ theta ∧ theta ≤ (2 / 5 : ℝ) ∧ Valid left ∧ Valid right ∧
      width left = row.H ∧ width right = row.H ∧
      height left = theta * row.endpoint ∧ height right = (1 - theta) * row.endpoint

def toBudgetTree : EndpointHistory → Geometry.EndpointTree
  | waiting _ H => .node H .empty .empty
  | processed row _ left right => .node row.H (toBudgetTree left) (toBudgetTree right)

/-- Starting a row creates two concrete waiting endpoint jobs with exactly
the dimensions of `endpoint_split_geometry`. -/
def freshSplit (row : ProcessedRow) (theta : ℝ) : EndpointHistory :=
  processed row theta (waiting row.H (theta * row.endpoint))
    (waiting row.H ((1 - theta) * row.endpoint))

theorem freshSplit_valid (row : ProcessedRow) {theta : ℝ}
    (ht₀ : (1 / 3 : ℝ) ≤ theta) (ht₁ : theta ≤ (2 / 5 : ℝ)) :
    (freshSplit row theta).Valid := by
  obtain ⟨hleft, hright⟩ := endpoint_natural_width_closure row.height_pos row.endpoint_reserve
    row.endpoint_small ht₀ ht₁
  have hH := row.height_pos
  exact ⟨ht₀, ht₁, ⟨hleft.1, by linarith [hleft.2.1]⟩,
    ⟨hright.1, by linarith [hright.2.1]⟩, rfl, rfl, rfl, rfl⟩

theorem freshSplit_child_natural_widths (row : ProcessedRow) {theta : ℝ}
    (ht₀ : (1 / 3 : ℝ) ≤ theta) (ht₁ : theta ≤ (2 / 5 : ℝ)) :
    row.H ≤ 16 * (theta * row.endpoint) ^ (4 / 5 : ℝ) ∧
      row.H ≤ 16 * ((1 - theta) * row.endpoint) ^ (4 / 5 : ℝ) := by
  obtain ⟨hleft, hright⟩ := endpoint_natural_width_closure row.height_pos row.endpoint_reserve
    row.endpoint_small ht₀ ht₁
  exact ⟨hleft.2.2, hright.2.2⟩

/-- One processing step may occur at any waiting node of the finite history.
The row used at that node has exactly its parent's stored dimensions. -/
inductive ProcessStep : EndpointHistory → EndpointHistory → Prop
  | start (row : ProcessedRow) (theta : ℝ)
      (lower : (1 / 3 : ℝ) ≤ theta) (upper : theta ≤ (2 / 5 : ℝ)) :
      ProcessStep (waiting row.W row.H) (freshSplit row theta)
  | left {row : ProcessedRow} {theta : ℝ} {before after right : EndpointHistory}
      (step : ProcessStep before after) :
      ProcessStep (processed row theta before right) (processed row theta after right)
  | right {row : ProcessedRow} {theta : ℝ} {left before after : EndpointHistory}
      (step : ProcessStep before after) :
      ProcessStep (processed row theta left before) (processed row theta left after)

theorem ProcessStep.dimensions {before after : EndpointHistory} (step : ProcessStep before after) :
    after.width = before.width ∧ after.height = before.height := by
  cases step <;> exact ⟨rfl, rfl⟩

/-- The actual recursive processing rule preserves validity. Thus validity
need not be supplied independently for every already-created node. -/
theorem ProcessStep.preserves_valid {before after : EndpointHistory}
    (step : ProcessStep before after) (h : before.Valid) : after.Valid := by
  induction step with
  | start row theta lower upper => exact freshSplit_valid row lower upper
  | @left row theta before after right step ih =>
      rcases h with ⟨ht₀, ht₁, hl, hr, hwl, hwr, hhl, hhr⟩
      obtain ⟨hw, hh⟩ := step.dimensions
      exact ⟨ht₀, ht₁, ih hl, hr, hw.trans hwl, hwr, hh.trans hhl, hhr⟩
  | @right row theta left before after step ih =>
      rcases h with ⟨ht₀, ht₁, hl, hr, hwl, hwr, hhl, hhr⟩
      obtain ⟨hw, hh⟩ := step.dimensions
      exact ⟨ht₀, ht₁, hl, ih hr, hwl, hw.trans hwr, hhl, hh.trans hhr⟩

def cutHeightSum : EndpointHistory → ℝ
  | waiting _ _ => 0
  | processed row _ left right => row.H + cutHeightSum left + cutHeightSum right

def totalSemiperimeter : EndpointHistory → ℝ
  | waiting W H => W + H
  | processed row _ left right => row.W + row.H + totalSemiperimeter left + totalSemiperimeter right

theorem toBudgetTree_root (history : EndpointHistory) :
    history.toBudgetTree.rootHeight = history.height := by cases history <;> rfl

theorem toBudgetTree_generation_one (history : EndpointHistory) :
    history.toBudgetTree.generationSum 1 = history.childrenHeight := by
  cases history with
  | waiting W H => simp [toBudgetTree, Geometry.EndpointTree.generationSum, childrenHeight]
  | processed row theta left right =>
      simp only [toBudgetTree, Geometry.EndpointTree.generationSum,
        Geometry.EndpointTree.generationSum_zero, toBudgetTree_root, childrenHeight]

theorem height_positive (history : EndpointHistory) (h : history.Valid) : 0 < history.height := by
  cases history with
  | waiting W H => exact h.1
  | processed row theta left right => exact row.height_pos

theorem childrenHeight_eq_endpoint {row : ProcessedRow} {theta : ℝ} {left right : EndpointHistory}
    (h : (processed row theta left right).Valid) :
    (processed row theta left right).childrenHeight = row.endpoint := by
  rcases h with ⟨ht₀, ht₁, hl, hr, hwl, hwr, hhl, hhr⟩
  simp only [childrenHeight, hhl, hhr]
  ring

theorem childrenHeight_bound (history : EndpointHistory) (h : history.Valid) :
    history.childrenHeight ≤ (1 + Geometry.eta) * history.height := by
  cases history with
  | waiting W H =>
      have hh := h.1
      dsimp [childrenHeight, height, Geometry.eta]
      positivity
  | processed row theta left right =>
      rw [childrenHeight_eq_endpoint h]
      exact row.endpoint_small

/-- This holds whether the node has been processed or is still waiting; in
the latter case its zero next-generation contribution is checked explicitly. -/
theorem childrenHeight_after_removal (history : EndpointHistory) (h : history.Valid) (n : ℕ)
    (hn : (n : ℝ) * history.height ≤ history.width) :
    history.childrenHeight ≤ history.width - (n : ℝ) * (1 - Geometry.eta) * history.height := by
  cases history with
  | waiting W H =>
      have hH := h.1
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      dsimp [height, width] at hn
      dsimp [childrenHeight, width, height, Geometry.eta]
      have hprod := mul_nonneg hn0 hH.le
      nlinarith
  | processed row theta left right =>
      rw [childrenHeight_eq_endpoint h]
      exact row.endpoint_le_after_removal n hn

/-- The geometric processed-row history entails the former abstract tree
conditions. In particular two-generation contraction is proved here, not
included among the history assumptions. -/
theorem toBudgetTree_controlled (history : EndpointHistory) (h : history.Valid) :
    history.toBudgetTree.Controlled := by
  induction history with
  | waiting W H =>
      have hh := h.1
      simp only [toBudgetTree, Geometry.EndpointTree.Controlled,
        Geometry.EndpointTree.generationSum]
      dsimp [Geometry.eta, Geometry.contraction]
      exact ⟨hh.le, trivial, trivial, by linarith, by linarith⟩
  | processed row theta left right ihLeft ihRight =>
      have hfull := h
      rcases h with ⟨ht₀, ht₁, hl, hr, hwl, hwr, hhl, hhr⟩
      have he := row.endpoint_positive
      obtain ⟨h₁0, h₂0, h₁, h₂⟩ := Geometry.endpoint_child_heights row.height_pos
        he.le row.endpoint_small ht₀ ht₁
      have hone : left.height + right.height ≤ (1 + Geometry.eta) * row.H := by
        have hendpoint := row.endpoint_small
        change row.endpoint ≤ (1 + Geometry.eta) * row.H at hendpoint
        rw [hhl, hhr]
        nlinarith
      have hfirst : left.childrenHeight + right.childrenHeight ≤
          (1 + Geometry.eta) * row.endpoint := by
        have hleft := childrenHeight_bound left hl
        have hright := childrenHeight_bound right hr
        rw [hhl] at hleft
        rw [hhr] at hright
        nlinarith
      have hleftRemoved := childrenHeight_after_removal left hl 2 (by rw [hhl, hwl]; norm_num; linarith)
      have hrightRemoved := childrenHeight_after_removal right hr 1 (by rw [hhr, hwr]; norm_num; linarith)
      rw [hwl, hhl] at hleftRemoved
      rw [hwr, hhr] at hrightRemoved
      norm_num at hleftRemoved hrightRemoved
      have hsecond := Geometry.grandchildren_removed_width_bound he.le ht₀ hleftRemoved hrightRemoved
      have htwo := Geometry.two_generation_contraction hfirst hsecond
      change 0 ≤ row.H ∧ left.toBudgetTree.Controlled ∧ right.toBudgetTree.Controlled ∧
        left.toBudgetTree.generationSum 0 + right.toBudgetTree.generationSum 0 ≤
          (1 + Geometry.eta) * row.H ∧
        left.toBudgetTree.generationSum 1 + right.toBudgetTree.generationSum 1 ≤
          Geometry.contraction * row.H
      simpa only [Geometry.EndpointTree.generationSum_zero, toBudgetTree_root,
        toBudgetTree_generation_one] using ⟨row.height_pos.le, ihLeft hl, ihRight hr, hone, htwo⟩

/-- Consequently the budget applies to actual finite histories of the row
splitting rules, including all still-waiting endpoint nodes. -/
theorem actual_history_budget (history : EndpointHistory) (h : history.Valid) :
    history.toBudgetTree.totalHeight < 16 * history.height := by
  have hcontrolled := toBudgetTree_controlled history h
  have hpos : 0 < history.toBudgetTree.rootHeight := by
    rw [toBudgetTree_root]
    exact height_positive history h
  simpa only [toBudgetTree_root] using Geometry.EndpointTree.finite_tree_budget_strict
    history.toBudgetTree hcontrolled hpos

/-- The sum of heights of cuts actually made omits waiting rows and is
therefore no greater than the total shorter-side sum of all created nodes. -/
theorem cutHeightSum_le_totalHeight (history : EndpointHistory) (h : history.Valid) :
    history.cutHeightSum ≤ history.toBudgetTree.totalHeight := by
  induction history with
  | waiting W H =>
      simpa only [cutHeightSum, toBudgetTree, Geometry.EndpointTree.totalHeight, add_zero] using h.1.le
  | processed row theta left right ihLeft ihRight =>
      obtain ⟨ht₀, ht₁, hl, hr, hrest⟩ := h
      have hleft := ihLeft hl
      have hright := ihRight hr
      simp only [cutHeightSum, toBudgetTree, Geometry.EndpointTree.totalHeight]
      linarith

/-- This derives the half-perimeter accounting from the actual child
dimensions at each processed node. It is not an assumed scalar ledger. -/
theorem semiperimeter_from_actual_cuts (history : EndpointHistory) (h : history.Valid) :
    history.totalSemiperimeter ≤ history.width + history.height +
      (3 + Geometry.eta) * history.cutHeightSum := by
  induction history with
  | waiting W H => simp [totalSemiperimeter, width, height, cutHeightSum]
  | processed row theta left right ihLeft ihRight =>
      rcases h with ⟨ht₀, ht₁, hl, hr, hwl, hwr, hhl, hhr⟩
      have hleft := ihLeft hl
      have hright := ihRight hr
      rw [hwl, hhl] at hleft
      rw [hwr, hhr] at hright
      have he := row.endpoint_small
      change row.endpoint ≤ (1 + Geometry.eta) * row.H at he
      simp only [totalSemiperimeter, width, height, cutHeightSum]
      nlinarith

/-- The ordinary-row 18/55 budget, now for the actual two endpoint histories.
The parent may be a main row or a principal-gap row: only the dimensions of
its endpoint and the real splitting rule enter this implication. -/
theorem ordinary_row_actual_budgets {H e theta : ℝ}
    (hH : 0 < H) (heH : e ≤ (1 + Geometry.eta) * H)
    (left right : EndpointHistory) (hl : left.Valid) (hr : right.Valid)
    (hwl : left.width = H) (hwr : right.width = H)
    (hhl : left.height = theta * e) (hhr : right.height = (1 - theta) * e) :
    H + left.cutHeightSum + right.cutHeightSum < 18 * H ∧
      left.totalSemiperimeter + right.totalSemiperimeter < 55 * H := by
  have hleftTotal := actual_history_budget left hl
  have hrightTotal := actual_history_budget right hr
  rw [hhl] at hleftTotal
  rw [hhr] at hrightTotal
  have hleftCuts := cutHeightSum_le_totalHeight left hl
  have hrightCuts := cutHeightSum_le_totalHeight right hr
  have hleftSemi := semiperimeter_from_actual_cuts left hl
  have hrightSemi := semiperimeter_from_actual_cuts right hr
  rw [hwl, hhl] at hleftSemi
  rw [hwr, hhr] at hrightSemi
  have hcuts : H + left.cutHeightSum + right.cutHeightSum < 18 * H := by
    dsimp [Geometry.eta] at heH
    nlinarith
  refine ⟨hcuts, ?_⟩
  dsimp [Geometry.eta] at heH hleftSemi hrightSemi
  nlinarith

end EndpointHistory

end

end TailPacking.RowPacking
