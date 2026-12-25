import ProofFormalization.PackingState
import ProofFormalization.AffineBoxes

/-!
# Concrete row and strip operations in the global geometric state
-/

namespace TailPacking.PackingState

open Set MeasureTheory

noncomputable section

namespace Rectangle

def map (x y : ℝ) (swapped : Bool) (r : Rectangle) : Rectangle :=
  if swapped then
    ⟨x + r.y, y + r.x, r.height, r.width, r.height_nonnegative, r.width_nonnegative⟩
  else ⟨x + r.x, y + r.y, r.width, r.height, r.width_nonnegative, r.height_nonnegative⟩

theorem map_region (x y : ℝ) (swapped : Bool) (r : Rectangle) :
    (r.map x y swapped).region = AffineBoxes.mapPoint x y swapped '' r.region := by
  simp only [region]
  rw [AffineBoxes.image_box]
  cases swapped <;> rfl

end Rectangle

namespace State

def familyRectangles {ι : Type*} [Fintype ι] (state : State)
    (labels : ι → PieceId) (rectangles : ι → Rectangle) : PieceId → Rectangle := by
  classical
  exact fun key => if h : ∃ i, labels i = key then rectangles h.choose else state.rectangles key

def refineFamily {ι : Type*} [Fintype ι] (state : State) (parent : PieceId)
    (labels : ι → PieceId) (rectangles : ι → Rectangle) : State := by
  classical
  exact state.refine parent (Finset.univ.image labels) (familyRectangles state labels rectangles)

theorem familyRectangles_at {ι : Type*} [Fintype ι] (state : State)
    (labels : ι → PieceId) (rectangles : ι → Rectangle) (hinj : Function.Injective labels) (i : ι) :
    familyRectangles state labels rectangles (labels i) = rectangles i := by
  classical
  have hex : ∃ j, labels j = labels i := ⟨i, rfl⟩
  simp only [familyRectangles, dif_pos hex]
  rw [hinj hex.choose_spec]

/-- A finitely indexed geometric partition supplies the actual children for
the certified global refinement operation. -/
theorem refineFamily_valid {ι : Type*} [Fintype ι] {side : ℝ} {state : State}
    (h : state.Valid side) (parent : PieceId) (hparent : parent ∈ state.active)
    (labels : ι → PieceId) (rectangles : ι → Rectangle) (hinj : Function.Injective labels)
    (hfresh : ∀ i, labels i ∉ state.active.erase parent)
    (hcover : (⋃ i, (rectangles i).region) = (state.rectangles parent).region)
    (hdisjoint : Pairwise (fun i j => Disjoint (interior (rectangles i).region)
      (interior (rectangles j).region)))
    (htiles : ∀ i n, labels i = .tile n → ∃ p : Placement, (rectangles i).region = rectangleSet n p) :
    (state.refineFamily parent labels rectangles).Valid side := by
  classical
  apply refine_valid h parent hparent (Finset.univ.image labels) (familyRectangles state labels rectangles)
  · intro key hkey
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hkey
    exact hfresh i
  · rw [← hcover]
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨key, hkey, hz⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hkey
      rw [familyRectangles_at state labels rectangles hinj i] at hz
      exact ⟨i, hz⟩
    · rintro ⟨i, hz⟩
      refine ⟨labels i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, ?_⟩
      rw [familyRectangles_at state labels rectangles hinj i]
      exact hz
  · intro key hkey key' hkey' hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hkey
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hkey'
    rw [familyRectangles_at state labels rectangles hinj i, familyRectangles_at state labels rectangles hinj j]
    exact hdisjoint (fun hij => hne (congrArg labels hij))
  · intro n hn
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hn
    rw [← heq, familyRectangles_at state labels rectangles hinj i]
    exact htiles i n heq

theorem refineFamily_keeps_prefix {ι : Type*} [Fintype ι] {state : State} {m N : ℕ}
    (h : state.HasPlacedPrefix m N) (parent : PieceId) (labels : ι → PieceId)
    (rectangles : ι → Rectangle) (hparent : ∀ n, parent ≠ .tile n) :
    (state.refineFamily parent labels rectangles).HasPlacedPrefix m N := by
  classical
  exact refine_preserves_prefix h parent _ _ hparent

theorem refineFamily_noEarlierTiles {ι : Type*} [Fintype ι] {state : State} {m : ℕ}
    (h : state.NoEarlierTiles m) (parent : PieceId) (labels : ι → PieceId)
    (rectangles : ι → Rectangle) (hnew : ∀ i n, labels i = .tile n → m ≤ n) :
    (state.refineFamily parent labels rectangles).NoEarlierTiles m := by
  classical
  apply refine_preserves_noEarlierTiles h parent _ _
  intro n hn
  obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hn
  exact hnew i n heq

theorem refineFamily_new_label {ι : Type*} [Fintype ι] (state : State) (parent : PieceId)
    (labels : ι → PieceId) (rectangles : ι → Rectangle) (i : ι) :
    labels i ∈ (state.refineFamily parent labels rectangles).active := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

end State

namespace RowOperation

/-- Finite row data shared by floor-demand inherited rows and greedily chosen
main rows. The global geometry uses the actual finite index set, not a
particular method of selecting it. -/
structure PrescribedRow where
  W : ℝ
  H : ℝ
  demand : ℕ
  indices : ℕ → ℕ
  height_pos : 0 < H
  indices_distinct : Set.InjOn indices (Set.Iio demand)
  tile_height_upper : ∀ j < demand, tileHeight (indices j) false ≤ H
  width_fits : RowPacking.rowOffset (fun j => tileWidth (indices j) false) demand < W

namespace PrescribedRow

def endpoint (row : PrescribedRow) : ℝ :=
  row.W - RowPacking.rowOffset (fun j => tileWidth (row.indices j) false) row.demand

theorem endpoint_positive (row : PrescribedRow) : 0 < row.endpoint := sub_pos.mpr row.width_fits

def ofProcessed (row : RowPacking.ProcessedRow) : PrescribedRow :=
  ⟨row.W, row.H, row.demand, row.indices, row.height_pos, row.indices_distinct,
    row.tile_height_upper, by
      have he := row.endpoint_positive
      dsimp [RowPacking.ProcessedRow.endpoint] at he
      linarith⟩

end PrescribedRow

abbrev Tags (row : PrescribedRow) := (Fin row.demand × Bool) ⊕ Unit

def localRectangle (row : PrescribedRow) : Tags row → Rectangle
  | .inl (j, true) =>
      ⟨RowPacking.rowOffset (fun i => tileWidth (row.indices i) false) j,
        row.H - tileHeight (row.indices j) false, tileWidth (row.indices j) false,
        tileHeight (row.indices j) false, tileWidth_nonneg _ _, tileHeight_nonneg _ _⟩
  | .inl (j, false) =>
      ⟨RowPacking.rowOffset (fun i => tileWidth (row.indices i) false) j, 0,
        tileWidth (row.indices j) false, row.H - tileHeight (row.indices j) false,
        tileWidth_nonneg _ _, sub_nonneg.mpr (row.tile_height_upper j j.isLt)⟩
  | .inr _ =>
      ⟨RowPacking.rowOffset (fun i => tileWidth (row.indices i) false) row.demand, 0,
        row.endpoint, row.H, row.endpoint_positive.le, row.height_pos.le⟩

def labels (row : PrescribedRow) (endpointId : ℕ) : Tags row → PieceId
  | .inl (j, true) => .tile (row.indices j)
  | .inl (j, false) => .principal (row.indices j)
  | .inr _ => .endpoint endpointId

theorem labels_injective (row : PrescribedRow) (endpointId : ℕ) :
    Function.Injective (labels row endpointId) := by
  intro i j hij
  cases i with
  | inl i =>
      rcases i with ⟨i, ti⟩
      cases j with
      | inl j =>
          rcases j with ⟨j, tj⟩
          cases ti <;> cases tj <;> simp only [labels, PieceId.principal.injEq, PieceId.tile.injEq] at hij
          · have heq : i = j := Fin.ext (row.indices_distinct i.isLt j.isLt hij)
            exact congrArg (fun k => Sum.inl (k, false)) heq
          · cases hij
          · cases hij
          · have heq : i = j := Fin.ext (row.indices_distinct i.isLt j.isLt hij)
            exact congrArg (fun k => Sum.inl (k, true)) heq
      | inr u => cases ti <;> cases hij
  | inr u =>
      cases j with
      | inl j => rcases j with ⟨j, tj⟩; cases tj <;> cases hij
      | inr v => cases u; cases v; rfl

theorem localRectangle_region (row : PrescribedRow) (i : Tags row) :
    (localRectangle row i).region =
      RowPacking.pieceSet (fun j => tileWidth (row.indices j) false)
        (fun j => tileHeight (row.indices j) false) row.W row.H row.demand i := by
  cases i with
  | inl i => rcases i with ⟨j, tj⟩; cases tj <;> rfl
  | inr u => rfl

theorem local_coverage (row : PrescribedRow) :
    (⋃ i : Tags row, (localRectangle row i).region) = RowPacking.rowSet row.W row.H := by
  simp_rw [localRectangle_region]
  have hwidth : RowPacking.rowOffset (fun j => tileWidth (row.indices j) false) row.demand ≤ row.W := by
    have he := row.endpoint_positive
    dsimp [PrescribedRow.endpoint] at he
    linarith
  have hdecomp := RowPacking.row_decomposition (fun j => tileWidth (row.indices j) false)
    (fun j => tileHeight (row.indices j) false) row.W row.H row.demand
    (fun _ => tileWidth_nonneg _ _) (fun _ _ => tileHeight_nonneg _ _) row.tile_height_upper hwidth
  rw [hdecomp]
  ext z
  simp only [Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | inl i =>
        rcases i with ⟨j, tj⟩
        cases tj with
        | false => exact Or.inl ⟨j, Or.inr hi⟩
        | true => exact Or.inl ⟨j, Or.inl hi⟩
    | inr u => exact Or.inr hi
  · rintro (⟨j, hj | hj⟩ | he)
    · exact ⟨Sum.inl (j, true), hj⟩
    · exact ⟨Sum.inl (j, false), hj⟩
    · exact ⟨Sum.inr (), he⟩

theorem local_disjoint (row : PrescribedRow) :
    Pairwise (fun i j : Tags row => Disjoint (interior (localRectangle row i).region)
      (interior (localRectangle row j).region)) := by
  simp_rw [localRectangle_region]
  exact RowPacking.row_piece_interiors_pairwise _ _ _ _ _ (fun _ => tileWidth_nonneg _ _)

theorem labels_ne_primary (row : PrescribedRow) (endpointId : ℕ) (i : Tags row) :
    labels row endpointId i ≠ .primary := by
  cases i with
  | inl i => rcases i with ⟨j, tj⟩; cases tj <;> simp [labels]
  | inr u => simp [labels]

theorem local_tile_shape (row : PrescribedRow) (endpointId : ℕ)
    (i : Tags row) (n : ℕ) (hin : labels row endpointId i = .tile n) :
    ∃ p : Placement, (localRectangle row i).region = rectangleSet n p := by
  cases i with
  | inl i =>
      rcases i with ⟨j, tj⟩
      cases tj with
      | false => cases hin
      | true =>
          have hindex : row.indices j = n := PieceId.tile.inj hin
          subst n
          exact ⟨RowPacking.rowPlacement row.indices row.H j,
            (RowPacking.row_rectangleSet_eq row.indices row.H j).symm⟩
  | inr u => cases hin

def mappedRectangle (row : PrescribedRow) (x y : ℝ) (swapped : Bool) (i : Tags row) : Rectangle :=
  (localRectangle row i).map x y swapped

def start (state : State) (parent : PieceId) (row : PrescribedRow)
    (x y : ℝ) (swapped : Bool) (endpointId : ℕ) : State :=
  state.refineFamily parent (labels row endpointId) (mappedRectangle row x y swapped)

/-- Start an inherited row in its actual global parent rectangle. The only
global side conditions are its matching position/orientation and fresh piece
labels; local packing and the entire new partition are constructed above. -/
theorem start_valid {side : ℝ} {state : State} (h : state.Valid side)
    (parent : PieceId) (hparent : parent ∈ state.active) (row : PrescribedRow)
    (x y : ℝ) (swapped : Bool) (endpointId : ℕ)
    (hparentGeometry : (state.rectangles parent).region =
      AffineBoxes.mapPoint x y swapped '' RowPacking.rowSet row.W row.H)
    (hfresh : ∀ i : Tags row, labels row endpointId i ∉ state.active.erase parent) :
    (start state parent row x y swapped endpointId).Valid side := by
  apply State.refineFamily_valid h parent hparent (labels row endpointId) (mappedRectangle row x y swapped)
    (labels_injective row endpointId) hfresh
  · simp only [mappedRectangle, Rectangle.map_region]
    rw [← Set.image_iUnion, local_coverage row, ← hparentGeometry]
  · intro i j hij
    simp only [mappedRectangle, Rectangle.map_region]
    exact AffineBoxes.disjoint_interiors_image x y swapped (local_disjoint row hij)
  · intro i n hin
    cases i with
    | inl i =>
        rcases i with ⟨j, tj⟩
        cases tj with
        | false => cases hin
        | true =>
            have hindex : row.indices j = n := PieceId.tile.inj hin
            subst n
            refine ⟨AffineBoxes.mapPlacement x y swapped (RowPacking.rowPlacement row.indices row.H j), ?_⟩
            rw [mappedRectangle, Rectangle.map_region, ← AffineBoxes.image_rectangleSet]
            exact congrArg (fun s => AffineBoxes.mapPoint x y swapped '' s)
              (RowPacking.row_rectangleSet_eq row.indices row.H j).symm
    | inr u => cases hin

theorem start_contains_selected_tile (state : State) (parent : PieceId) (row : PrescribedRow)
    (x y : ℝ) (swapped : Bool) (endpointId : ℕ) (j : Fin row.demand) :
    PieceId.tile (row.indices j) ∈ (start state parent row x y swapped endpointId).active :=
  State.refineFamily_new_label state parent _ _ (Sum.inl (j, true))

theorem start_keeps_prefix {state : State} {m N : ℕ} (h : state.HasPlacedPrefix m N)
    (parent : PieceId) (hparent : ∀ n, parent ≠ .tile n) (row : PrescribedRow)
    (x y : ℝ) (swapped : Bool) (endpointId : ℕ) :
    (start state parent row x y swapped endpointId).HasPlacedPrefix m N :=
  State.refineFamily_keeps_prefix h parent _ _ hparent

theorem start_noEarlierTiles {state : State} {m : ℕ} (h : state.NoEarlierTiles m)
    (parent : PieceId) (row : PrescribedRow) (x y : ℝ) (swapped : Bool) (endpointId : ℕ)
    (hindices : ∀ j < row.demand, m ≤ row.indices j) :
    (start state parent row x y swapped endpointId).NoEarlierTiles m := by
  apply State.refineFamily_noEarlierTiles h parent _ _
  intro i n hin
  cases i with
  | inl i =>
      rcases i with ⟨j, tj⟩
      cases tj with
      | false => cases hin
      | true => exact (PieceId.tile.inj hin) ▸ hindices j j.isLt
  | inr u => cases hin

/-- The first selected physical index may now be counted as placed. Every
other selected index remains a reserved tile according to `categoryAt`. -/
theorem start_and_advance_cursor {state : State} {m N : ℕ} (h : state.HasPlacedPrefix m N)
    (parent : PieceId) (hparent : ∀ n, parent ≠ .tile n) (row : PrescribedRow)
    (x y : ℝ) (swapped : Bool) (endpointId : ℕ) (hk : 0 < row.demand)
    (hfirst : row.indices 0 = N) :
    (start state parent row x y swapped endpointId).HasPlacedPrefix m (N + 1) := by
  apply State.advance_cursor (start_keeps_prefix h parent hparent row x y swapped endpointId)
  have htile := start_contains_selected_tile state parent row x y swapped endpointId ⟨0, hk⟩
  simpa only [hfirst] using htile

end RowOperation

namespace MainRowOperation

abbrev Tags (row : RowOperation.PrescribedRow) := (RowOperation.Tags row) ⊕ Unit

def labels (row : RowOperation.PrescribedRow) (endpointId : ℕ) : Tags row → PieceId
  | .inl i => RowOperation.labels row endpointId i
  | .inr _ => .primary

theorem labels_injective (row : RowOperation.PrescribedRow) (endpointId : ℕ) :
    Function.Injective (labels row endpointId) := by
  intro i j hij
  cases i with
  | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (RowOperation.labels_injective row endpointId hij)
      | inr u => exact False.elim (RowOperation.labels_ne_primary row endpointId i hij)
  | inr u =>
      cases j with
      | inl j => exact False.elim (RowOperation.labels_ne_primary row endpointId j hij.symm)
      | inr v => cases u; cases v; rfl

def localRectangle (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide) :
    Tags row → Rectangle
  | .inl i => RowOperation.localRectangle row i
  | .inr _ =>
      ⟨0, row.H, row.W, longSide - row.H,
        (RowPacking.prefix_nonnegative _ (fun _ => tileWidth_nonneg _ _) row.demand).trans row.width_fits.le,
        sub_nonneg.mpr hfit⟩

theorem strip_decomposition (W H longSide : ℝ) (hH : 0 ≤ H) (hfit : H ≤ longSide) :
    RowPacking.rowSet W longSide = RowPacking.rowSet W H ∪ RowPacking.box 0 H W (longSide - H) := by
  ext z
  simp only [RowPacking.rowSet, RowPacking.box, Set.mem_union, Set.mem_prod, Set.mem_Icc, zero_add]
  constructor
  · rintro ⟨hx, hy⟩
    by_cases hcut : z.2 ≤ H
    · exact Or.inl ⟨hx, hy.1, hcut⟩
    · exact Or.inr ⟨hx, by linarith, by linarith [hy.2]⟩
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact ⟨hx, hy.1, by linarith [hy.2]⟩
    · exact ⟨hx, by linarith [hy.1], by linarith [hy.2]⟩

theorem local_coverage (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide) :
    (⋃ i : Tags row, (localRectangle row longSide hfit i).region) = RowPacking.rowSet row.W longSide := by
  have hdecomp := strip_decomposition row.W row.H longSide row.height_pos.le hfit
  rw [hdecomp, ← RowOperation.local_coverage row]
  ext z
  simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | inl i => exact Or.inl ⟨i, hi⟩
    | inr u => exact Or.inr hi
  · rintro (⟨i, hi⟩ | hp)
    · exact ⟨Sum.inl i, hi⟩
    · exact ⟨Sum.inr (), hp⟩

theorem local_disjoint (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide) :
    Pairwise (fun i j : Tags row => Disjoint (interior (localRectangle row longSide hfit i).region)
      (interior (localRectangle row longSide hfit j).region)) := by
  have hsubset : ∀ i : RowOperation.Tags row,
      (RowOperation.localRectangle row i).region ⊆ RowPacking.rowSet row.W row.H := by
    intro i
    rw [← RowOperation.local_coverage row]
    intro z hz
    exact Set.mem_iUnion.mpr ⟨i, hz⟩
  have hsep : Disjoint (interior (RowPacking.rowSet row.W row.H))
      (interior (RowPacking.box 0 row.H row.W (longSide - row.H))) :=
    RowPacking.boxes_disjoint_of_vertical (by simp)
  intro i j hij
  cases i with
  | inl i =>
      cases j with
      | inl j => exact RowOperation.local_disjoint row (by intro heq; exact hij (congrArg Sum.inl heq))
      | inr u => exact hsep.mono_left (interior_mono (hsubset i))
  | inr u =>
      cases j with
      | inl j => exact (hsep.mono_left (interior_mono (hsubset j))).symm
      | inr v => exact False.elim (hij (by cases u; cases v; rfl))

def mappedRectangle (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (i : Tags row) : Rectangle :=
  (localRectangle row longSide hfit i).map x y swapped

/-- A main-row update removes a full strip and adds its tiles and gaps while
reusing the primary label for the one remaining rectangular reservoir. -/
def start (state : State) (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (endpointId : ℕ) : State :=
  state.refineFamily .primary (labels row endpointId) (mappedRectangle row longSide hfit x y swapped)

theorem start_valid {side : ℝ} {state : State} (h : state.Valid side)
    (hprimary : PieceId.primary ∈ state.active) (row : RowOperation.PrescribedRow)
    (longSide : ℝ) (hfit : row.H ≤ longSide) (x y : ℝ) (swapped : Bool) (endpointId : ℕ)
    (hparentGeometry : (state.rectangles .primary).region =
      AffineBoxes.mapPoint x y swapped '' RowPacking.rowSet row.W longSide)
    (hfresh : ∀ i : RowOperation.Tags row,
      RowOperation.labels row endpointId i ∉ state.active.erase .primary) :
    (start state row longSide hfit x y swapped endpointId).Valid side := by
  apply State.refineFamily_valid h .primary hprimary (labels row endpointId)
    (mappedRectangle row longSide hfit x y swapped) (labels_injective row endpointId)
  · intro i
    cases i with
    | inl i => exact hfresh i
    | inr u => simp [labels]
  · simp only [mappedRectangle, Rectangle.map_region]
    rw [← Set.image_iUnion, local_coverage row longSide hfit, ← hparentGeometry]
  · intro i j hij
    simp only [mappedRectangle, Rectangle.map_region]
    exact AffineBoxes.disjoint_interiors_image x y swapped (local_disjoint row longSide hfit hij)
  · intro i n hin
    cases i with
    | inl i =>
        obtain ⟨p, hp⟩ := RowOperation.local_tile_shape row endpointId i n hin
        refine ⟨AffineBoxes.mapPlacement x y swapped p, ?_⟩
        rw [mappedRectangle, Rectangle.map_region, ← AffineBoxes.image_rectangleSet]
        exact congrArg (fun s => AffineBoxes.mapPoint x y swapped '' s) hp
    | inr u => cases hin

theorem start_keeps_prefix {state : State} {m N : ℕ} (h : state.HasPlacedPrefix m N)
    (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (endpointId : ℕ) :
    (start state row longSide hfit x y swapped endpointId).HasPlacedPrefix m N :=
  State.refineFamily_keeps_prefix h .primary _ _ (by intro n; simp)

theorem start_noEarlierTiles {state : State} {m : ℕ} (h : state.NoEarlierTiles m)
    (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (endpointId : ℕ)
    (hindices : ∀ j < row.demand, m ≤ row.indices j) :
    (start state row longSide hfit x y swapped endpointId).NoEarlierTiles m := by
  apply State.refineFamily_noEarlierTiles h .primary _ _
  intro i n hin
  cases i with
  | inl i =>
      cases i with
      | inl i =>
          rcases i with ⟨j, tj⟩
          cases tj with
          | false => cases hin
          | true => exact (PieceId.tile.inj hin) ▸ hindices j j.isLt
      | inr u => cases hin
  | inr u => cases hin

theorem start_contains_selected_tile (state : State) (row : RowOperation.PrescribedRow)
    (longSide : ℝ) (hfit : row.H ≤ longSide) (x y : ℝ) (swapped : Bool) (endpointId : ℕ)
    (j : Fin row.demand) :
    PieceId.tile (row.indices j) ∈ (start state row longSide hfit x y swapped endpointId).active :=
  State.refineFamily_new_label state .primary _ _ (Sum.inl (Sum.inl (j, true)))

theorem start_and_advance_cursor {state : State} {m N : ℕ} (h : state.HasPlacedPrefix m N)
    (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (endpointId : ℕ) (hk : 0 < row.demand) (hfirst : row.indices 0 = N) :
    (start state row longSide hfit x y swapped endpointId).HasPlacedPrefix m (N + 1) := by
  apply State.advance_cursor (start_keeps_prefix h row longSide hfit x y swapped endpointId)
  have htile := start_contains_selected_tile state row longSide hfit x y swapped endpointId ⟨0, hk⟩
  simpa only [hfirst] using htile

end MainRowOperation

namespace EndpointOperation

def labels (leftId rightId : ℕ) (side : Bool) : PieceId :=
  .endpoint (if side then rightId else leftId)

theorem labels_injective {leftId rightId : ℕ} (hne : leftId ≠ rightId) :
    Function.Injective (labels leftId rightId) := by
  intro i j hij
  cases i <;> cases j <;> simp_all [labels]

def localRectangle (H e theta : ℝ) (hH : 0 ≤ H) (he : 0 ≤ e)
    (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) (side : Bool) : Rectangle :=
  if side then ⟨theta * e, 0, (1 - theta) * e, H,
    mul_nonneg (sub_nonneg.mpr ht₁) he, hH⟩
  else ⟨0, 0, theta * e, H, mul_nonneg ht₀ he, hH⟩

def split (state : State) (parent : PieceId) (H e theta : ℝ) (hH : 0 ≤ H) (he : 0 ≤ e)
    (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) (x y : ℝ) (swapped : Bool) (leftId rightId : ℕ) : State :=
  state.refineFamily parent (labels leftId rightId)
    (fun side => (localRectangle H e theta hH he ht₀ ht₁ side).map x y swapped)

theorem split_valid {side : ℝ} {state : State} (h : state.Valid side)
    (parent : PieceId) (hparent : parent ∈ state.active)
    (H e theta : ℝ) (hH : 0 ≤ H) (he : 0 ≤ e) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (x y : ℝ) (swapped : Bool) (leftId rightId : ℕ) (hne : leftId ≠ rightId)
    (hparentGeometry : (state.rectangles parent).region =
      AffineBoxes.mapPoint x y swapped '' RowPacking.box 0 0 e H)
    (hfresh : ∀ tag : Bool, labels leftId rightId tag ∉ state.active.erase parent) :
    (split state parent H e theta hH he ht₀ ht₁ x y swapped leftId rightId).Valid side := by
  apply State.refineFamily_valid h parent hparent (labels leftId rightId)
    (fun tag => (localRectangle H e theta hH he ht₀ ht₁ tag).map x y swapped)
    (labels_injective hne) hfresh
  · simp only [Rectangle.map_region]
    rw [← Set.image_iUnion, hparentGeometry]
    apply congrArg (fun s => AffineBoxes.mapPoint x y swapped '' s)
    have hsplit := (RowPacking.endpoint_split_geometry 0 0 H e theta he ht₀ ht₁).1
    rw [hsplit]
    ext z
    simp [localRectangle, Rectangle.region, Set.mem_union]
  · intro i j hij
    simp only [Rectangle.map_region]
    apply AffineBoxes.disjoint_interiors_image x y swapped
    have hsplit := (RowPacking.endpoint_split_geometry 0 0 H e theta he ht₀ ht₁).2
    cases i <;> cases j <;> simp only [localRectangle, Bool.false_eq_true, ↓reduceIte] at *
    · exact False.elim (hij rfl)
    · simpa only [Rectangle.region, zero_add] using hsplit
    · simpa only [Rectangle.region, zero_add] using hsplit.symm
    · exact False.elim (hij rfl)
  · intro tag n hin
    cases tag <;> cases hin

theorem split_keeps_prefix {state : State} {m N : ℕ} (h : state.HasPlacedPrefix m N)
    (parent : PieceId) (hparent : ∀ n, parent ≠ .tile n)
    (H e theta : ℝ) (hH : 0 ≤ H) (he : 0 ≤ e) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (x y : ℝ) (swapped : Bool) (leftId rightId : ℕ) :
    (split state parent H e theta hH he ht₀ ht₁ x y swapped leftId rightId).HasPlacedPrefix m N :=
  State.refineFamily_keeps_prefix h parent _ _ hparent

theorem split_noEarlierTiles {state : State} {m : ℕ} (h : state.NoEarlierTiles m)
    (parent : PieceId) (H e theta : ℝ) (hH : 0 ≤ H) (he : 0 ≤ e) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (x y : ℝ) (swapped : Bool) (leftId rightId : ℕ) :
    (split state parent H e theta hH he ht₀ ht₁ x y swapped leftId rightId).NoEarlierTiles m := by
  apply State.refineFamily_noEarlierTiles h parent _ _
  intro tag n hin
  cases tag <;> cases hin

end EndpointOperation

end

end TailPacking.PackingState
