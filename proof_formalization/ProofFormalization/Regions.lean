import ProofFormalization.Definitions
import ProofFormalization.Area

/-!
# Rectangles as measurable subsets of the plane

This module connects the coordinate predicates to geometric containment and
disjoint interiors, then proves the equal-area conclusion of Section 13.
The measure is ordinary two-dimensional Lebesgue measure on `ℝ × ℝ`.
-/

namespace TailPacking

open Set MeasureTheory

def rectangleSet (n : ℕ) (p : Placement) : Set (ℝ × ℝ) :=
  Icc p.1 (p.1 + tileWidth n p.2.2) ×ˢ
    Icc p.2.1 (p.2.1 + tileHeight n p.2.2)

def squareSet (s : ℝ) : Set (ℝ × ℝ) := Icc 0 s ×ˢ Icc 0 s

def coveredTail (m : ℕ) (f : ℕ → Placement) : Set (ℝ × ℝ) :=
  ⋃ k : ℕ, rectangleSet (m + k) (f (m + k))

/-- The shifted natural-number union is exactly the union over indices at least `m`. -/
theorem coveredTail_eq_iUnion_ge (m : ℕ) (f : ℕ → Placement) :
    coveredTail m f = ⋃ n : ℕ, ⋃ (_ : m ≤ n), rectangleSet n (f n) := by
  ext z
  simp only [coveredTail, mem_iUnion]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨m + k, Nat.le_add_right _ _, hk⟩
  · rintro ⟨n, hn, hz⟩
    refine ⟨n - m, ?_⟩
    simpa only [Nat.add_sub_of_le hn] using hz

theorem interior_rectangleSet (n : ℕ) (p : Placement) :
    interior (rectangleSet n p) =
      Ioo p.1 (p.1 + tileWidth n p.2.2) ×ˢ
        Ioo p.2.1 (p.2.1 + tileHeight n p.2.2) := by
  simp only [rectangleSet, interior_prod_eq, interior_Icc]

theorem fits_iff_rectangle_subset (s : ℝ) (n : ℕ) (p : Placement) :
    Fits s n p ↔ rectangleSet n p ⊆ squareSet s := by
  constructor
  · intro hp z hz
    exact ⟨⟨hp.1.trans hz.1.1, hz.1.2.trans hp.2.2.1⟩,
      ⟨hp.2.1.trans hz.2.1, hz.2.2.trans hp.2.2.2⟩⟩
  · intro h
    have hl : (p.1, p.2.1) ∈ rectangleSet n p :=
      ⟨⟨le_rfl, le_add_of_nonneg_right (tileWidth_nonneg n p.2.2)⟩,
       ⟨le_rfl, le_add_of_nonneg_right (tileHeight_nonneg n p.2.2)⟩⟩
    have hu : (p.1 + tileWidth n p.2.2, p.2.1 + tileHeight n p.2.2) ∈
        rectangleSet n p :=
      ⟨⟨le_add_of_nonneg_right (tileWidth_nonneg n p.2.2), le_rfl⟩,
       ⟨le_add_of_nonneg_right (tileHeight_nonneg n p.2.2), le_rfl⟩⟩
    exact ⟨(h hl).1.1, (h hl).2.1, (h hu).1.2, (h hu).2.2⟩

private theorem disjoint_open_intervals_iff {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    Disjoint (Ioo a b) (Ioo c d) ↔ b ≤ c ∨ d ≤ a := by
  rw [Ioo_disjoint_Ioo, min_le_iff, le_max_iff, le_max_iff]
  simp only [not_le.mpr hab, not_le.mpr hcd, false_or, or_false]

theorem separated_iff_disjoint_interiors (i j : ℕ) (hi : 0 < i) (hj : 0 < j)
    (p q : Placement) :
    Separated i j p q ↔
      Disjoint (interior (rectangleSet i p)) (interior (rectangleSet j q)) := by
  rw [interior_rectangleSet, interior_rectangleSet, disjoint_prod,
    disjoint_open_intervals_iff
      (lt_add_of_pos_right _ (tileWidth_pos hi p.2.2))
      (lt_add_of_pos_right _ (tileWidth_pos hj q.2.2)),
    disjoint_open_intervals_iff
      (lt_add_of_pos_right _ (tileHeight_pos hi p.2.2))
      (lt_add_of_pos_right _ (tileHeight_pos hj q.2.2))]
  simp only [Separated, or_assoc]

/-- This equivalence checks that the algebraic packing predicate has the intended meaning. -/
theorem isPacking_iff_geometric (m : ℕ) (hm : 1 ≤ m) (s : ℝ) (f : ℕ → Placement) :
    IsPacking m s f ↔
      (∀ n, m ≤ n → rectangleSet n (f n) ⊆ squareSet s) ∧
      ∀ i, m ≤ i → ∀ j, m ≤ j → i ≠ j →
        Disjoint (interior (rectangleSet i (f i)))
          (interior (rectangleSet j (f j))) := by
  constructor
  · intro hf
    refine ⟨fun n hn => (fits_iff_rectangle_subset s n (f n)).mp (hf.1 n hn), ?_⟩
    intro i him j hjm hij
    exact (separated_iff_disjoint_interiors i j (by omega) (by omega) (f i) (f j)).mp
      (hf.2 i him j hjm hij)
  · rintro ⟨hc, hd⟩
    refine ⟨fun n hn => (fits_iff_rectangle_subset s n (f n)).mpr (hc n hn), ?_⟩
    intro i him j hjm hij
    exact (separated_iff_disjoint_interiors i j (by omega) (by omega) (f i) (f j)).mpr
      (hd i him j hjm hij)

theorem tileWidth_mul_tileHeight (n : ℕ) (rotated : Bool) :
    tileWidth n rotated * tileHeight n rotated = tileArea n := by
  cases rotated <;> simp [tileWidth, tileHeight, tileArea, Nat.cast_add, Nat.cast_one, mul_comm]

theorem measurableSet_rectangleSet (n : ℕ) (p : Placement) :
    MeasurableSet (rectangleSet n p) := measurableSet_Icc.prod measurableSet_Icc

theorem measurableSet_coveredTail (m : ℕ) (f : ℕ → Placement) :
    MeasurableSet (coveredTail m f) :=
  MeasurableSet.iUnion (fun k => measurableSet_rectangleSet (m + k) (f (m + k)))

theorem volume_rectangleSet (n : ℕ) (p : Placement) :
    volume (rectangleSet n p) = ENNReal.ofReal (tileArea n) := by
  rw [rectangleSet, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    Real.volume_Icc, add_sub_cancel_left, add_sub_cancel_left,
    ← ENNReal.ofReal_mul (tileWidth_nonneg n p.2.2), tileWidth_mul_tileHeight]

theorem volume_interior_rectangleSet (n : ℕ) (p : Placement) :
    volume (interior (rectangleSet n p)) = ENNReal.ofReal (tileArea n) := by
  rw [interior_rectangleSet, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
    Real.volume_Ioo, add_sub_cancel_left, add_sub_cancel_left,
    ← ENNReal.ofReal_mul (tileWidth_nonneg n p.2.2), tileWidth_mul_tileHeight]

theorem volume_squareSet (s : ℝ) (hs : 0 ≤ s) :
    volume (squareSet s) = ENNReal.ofReal (s ^ 2) := by
  rw [squareSet, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    sub_zero, ← ENNReal.ofReal_mul hs, pow_two]

theorem IsPacking.coveredTail_subset {m : ℕ} {s : ℝ} {f : ℕ → Placement}
    (hf : IsPacking m s f) : coveredTail m f ⊆ squareSet s := by
  apply iUnion_subset
  intro k
  exact (fits_iff_rectangle_subset s (m + k) (f (m + k))).mp (hf.1 _ (by omega))

theorem IsPacking.interior_pairwise_disjoint {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    {f : ℕ → Placement} (hf : IsPacking m s f) :
    Pairwise (fun i j : ℕ =>
      Disjoint (interior (rectangleSet (m + i) (f (m + i))))
        (interior (rectangleSet (m + j) (f (m + j))))) := by
  intro i j hij
  exact (separated_iff_disjoint_interiors (m + i) (m + j) (by omega) (by omega)
    (f (m + i)) (f (m + j))).mp (hf.2 _ (by omega) _ (by omega) (by omega))

theorem IsPacking.volume_union_interiors {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    {f : ℕ → Placement} (hf : IsPacking m s f) :
    volume (⋃ k : ℕ, interior (rectangleSet (m + k) (f (m + k)))) =
      ENNReal.ofReal (1 / (m : ℝ)) := by
  rw [measure_iUnion (hf.interior_pairwise_disjoint hm)
    (fun _ => isOpen_interior.measurableSet)]
  simp_rw [volume_interior_rectangleSet]
  exact tsum_ofReal_tileArea_tail m hm

/-- An existing packing into its equal-area square covers that square almost everywhere.

The packing itself is an explicit hypothesis here.  This is not a theorem
asserting the existence of the packing; it establishes the area conclusion
once the geometric existence statement has been supplied.
-/
theorem IsPacking.uncovered_volume_zero {m : ℕ} (hm : 1 ≤ m) {f : ℕ → Placement}
    (hf : IsPacking m (tailSide m) f) :
    volume (squareSet (tailSide m) \ coveredTail m f) = 0 := by
  have hsq : volume (squareSet (tailSide m)) = ENNReal.ofReal (1 / (m : ℝ)) := by
    rw [volume_squareSet _ (tailSide_nonneg _), tailSide_sq]
  have hsub : (⋃ k : ℕ, interior (rectangleSet (m + k) (f (m + k)))) ⊆
      coveredTail m f :=
    iUnion_mono (fun _ => interior_subset)
  have hvol : volume (coveredTail m f) = ENNReal.ofReal (1 / (m : ℝ)) := by
    apply le_antisymm
    · exact (measure_mono hf.coveredTail_subset).trans_eq hsq
    · exact (hf.volume_union_interiors hm).symm.trans_le (measure_mono hsub)
  rw [measure_diff hf.coveredTail_subset (measurableSet_coveredTail m f).nullMeasurableSet
    (by rw [hvol]; exact ENNReal.ofReal_ne_top), hsq, hvol, tsub_self]

end TailPacking
