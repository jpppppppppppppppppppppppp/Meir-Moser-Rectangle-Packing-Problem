import ProofFormalization.RowPacking

/-!
# Translating and exchanging coordinates of local row decompositions

These transformations preserve closed regions, interiors and actual Lebesgue
measure. They allow local row operations to be used in a global packing state.
-/

namespace TailPacking.AffineBoxes

open Set MeasureTheory

def mapPoint (x y : ℝ) (swapped : Bool) (z : ℝ × ℝ) : ℝ × ℝ :=
  if swapped then (x + z.2, y + z.1) else (x + z.1, y + z.2)

def boxHomeomorph (x y : ℝ) (swapped : Bool) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  if swapped then (Homeomorph.prodComm ℝ ℝ).trans (Homeomorph.addLeft (x, y))
  else Homeomorph.addLeft (x, y)

theorem boxHomeomorph_apply (x y : ℝ) (swapped : Bool) (z : ℝ × ℝ) :
    boxHomeomorph x y swapped z = mapPoint x y swapped z := by
  cases swapped <;> rfl

theorem mapPoint_injective (x y : ℝ) (swapped : Bool) :
    Function.Injective (mapPoint x y swapped) := by
  have heq : (boxHomeomorph x y swapped : (ℝ × ℝ) → (ℝ × ℝ)) = mapPoint x y swapped :=
    funext (boxHomeomorph_apply x y swapped)
  rw [← heq]
  exact (boxHomeomorph x y swapped).injective

theorem interior_image (x y : ℝ) (swapped : Bool) (s : Set (ℝ × ℝ)) :
    interior (mapPoint x y swapped '' s) = mapPoint x y swapped '' interior s := by
  have heq : (boxHomeomorph x y swapped : (ℝ × ℝ) → (ℝ × ℝ)) = mapPoint x y swapped :=
    funext (boxHomeomorph_apply x y swapped)
  simpa only [heq] using ((boxHomeomorph x y swapped).image_interior s).symm

theorem disjoint_interiors_image (x y : ℝ) (swapped : Bool)
    {s t : Set (ℝ × ℝ)} (h : Disjoint (interior s) (interior t)) :
    Disjoint (interior (mapPoint x y swapped '' s))
      (interior (mapPoint x y swapped '' t)) := by
  rw [interior_image, interior_image]
  exact Set.disjoint_image_of_injective (mapPoint_injective x y swapped) h

theorem image_subset_image (x y : ℝ) (swapped : Bool)
    {s t : Set (ℝ × ℝ)} (h : s ⊆ t) :
    mapPoint x y swapped '' s ⊆ mapPoint x y swapped '' t := Set.image_mono h

theorem image_box (x y : ℝ) (swapped : Bool) (u v width height : ℝ) :
    mapPoint x y swapped '' RowPacking.box u v width height =
      if swapped then RowPacking.box (x + v) (y + u) height width
      else RowPacking.box (x + u) (y + v) width height := by
  cases swapped
  · ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      simp only [RowPacking.box, Set.mem_prod, Set.mem_Icc] at hz
      simp only [mapPoint, Bool.false_eq_true, ↓reduceIte, RowPacking.box, Set.mem_prod, Set.mem_Icc]
      exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
        ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
    · intro hp
      simp only [Bool.false_eq_true, ↓reduceIte, RowPacking.box, Set.mem_prod, Set.mem_Icc] at hp
      refine ⟨(p.1 - x, p.2 - y), ?_, ?_⟩
      · simp only [RowPacking.box, Set.mem_prod, Set.mem_Icc]
        exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
          ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
      · simp [mapPoint]
  · ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      simp only [RowPacking.box, Set.mem_prod, Set.mem_Icc] at hz
      simp only [mapPoint, ↓reduceIte, RowPacking.box, Set.mem_prod, Set.mem_Icc]
      exact ⟨⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩,
        ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩⟩
    · intro hp
      simp only [↓reduceIte, RowPacking.box, Set.mem_prod, Set.mem_Icc] at hp
      refine ⟨(p.2 - y, p.1 - x), ?_, ?_⟩
      · simp only [RowPacking.box, Set.mem_prod, Set.mem_Icc]
        exact ⟨⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩,
          ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩⟩
      · simp [mapPoint]

theorem image_rowSet (x y : ℝ) (swapped : Bool) (width height : ℝ) :
    mapPoint x y swapped '' RowPacking.rowSet width height =
      if swapped then RowPacking.box x y height width else RowPacking.box x y width height := by
  simpa [RowPacking.rowSet] using image_box x y swapped 0 0 width height

def mapPlacement (x y : ℝ) (swapped : Bool) (p : Placement) : Placement :=
  if swapped then (x + p.2.1, y + p.1, !p.2.2)
  else (x + p.1, y + p.2.1, p.2.2)

theorem image_rectangleSet (x y : ℝ) (swapped : Bool) (n : ℕ) (p : Placement) :
    mapPoint x y swapped '' rectangleSet n p = rectangleSet n (mapPlacement x y swapped p) := by
  change mapPoint x y swapped ''
    RowPacking.box p.1 p.2.1 (tileWidth n p.2.2) (tileHeight n p.2.2) = _
  rw [image_box]
  rcases p with ⟨u, v, rotated⟩
  cases swapped <;> cases rotated <;> rfl

theorem mapPoint_measurePreserving (x y : ℝ) (swapped : Bool) :
    MeasurePreserving (mapPoint x y swapped) volume volume := by
  have hadd := measurePreserving_add_left (volume : Measure (ℝ × ℝ)) (x, y)
  cases swapped
  · simpa only [mapPoint, Bool.false_eq_true, ↓reduceIte, Prod.mk_add_mk] using hadd
  · have hswap : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
      simpa only [Measure.volume_eq_prod] using
        (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
    simpa only [mapPoint, ↓reduceIte, Function.comp_def, Prod.mk_add_mk] using hadd.comp hswap

theorem mapPoint_measurableEmbedding (x y : ℝ) (swapped : Bool) :
    MeasurableEmbedding (mapPoint x y swapped) := by
  have heq : (boxHomeomorph x y swapped : (ℝ × ℝ) → (ℝ × ℝ)) = mapPoint x y swapped :=
    funext (boxHomeomorph_apply x y swapped)
  rw [← heq]
  exact (boxHomeomorph x y swapped).toMeasurableEquiv.measurableEmbedding

/-- Lebesgue measure is preserved even for arbitrary subsets; the measurable
embedding formulation establishes this without a measurability side condition. -/
theorem volume_image (x y : ℝ) (swapped : Bool) (s : Set (ℝ × ℝ)) :
    volume (mapPoint x y swapped '' s) = volume s := by
  have h := (mapPoint_measurePreserving x y swapped).measure_preimage_emb
    (mapPoint_measurableEmbedding x y swapped) (mapPoint x y swapped '' s)
  rw [Set.preimage_image_eq s (mapPoint_injective x y swapped)] at h
  exact h.symm

end TailPacking.AffineBoxes
