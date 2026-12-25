import ProofFormalization.SourceTracking
import ProofFormalization.PrimaryAreaBounds

/-!
# Exact endpoint semiperimeter ledger of the actual partition

The account is a sum over the current stored rectangles. Its row and split
identities are derived from the real finite state updates.
-/

namespace TailPacking.PackingState

open Set

noncomputable section

namespace Rectangle

def semiperimeter (r : Rectangle) : ℝ := r.width + r.height

theorem semiperimeter_nonnegative (r : Rectangle) : 0 ≤ r.semiperimeter :=
  add_nonneg r.width_nonnegative r.height_nonnegative

theorem semiperimeter_map (r : Rectangle) (x y : ℝ) (swapped : Bool) :
    (r.map x y swapped).semiperimeter = r.semiperimeter := by
  cases swapped <;> simp [map, semiperimeter, add_comm]

theorem dimensions_of_region_eq (r s : Rectangle) (heq : r.region = s.region) :
    r.width = s.width ∧ r.height = s.height := by
  have hrl : (r.x, r.y) ∈ r.region := by
    simp only [region, RowPacking.box, Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨le_rfl, by linarith [r.width_nonnegative]⟩, ⟨le_rfl, by linarith [r.height_nonnegative]⟩⟩
  have hru : (r.x + r.width, r.y + r.height) ∈ r.region := by
    simp only [region, RowPacking.box, Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨by linarith [r.width_nonnegative], le_rfl⟩, ⟨by linarith [r.height_nonnegative], le_rfl⟩⟩
  have hsl : (s.x, s.y) ∈ s.region := by
    simp only [region, RowPacking.box, Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨le_rfl, by linarith [s.width_nonnegative]⟩, ⟨le_rfl, by linarith [s.height_nonnegative]⟩⟩
  have hsu : (s.x + s.width, s.y + s.height) ∈ s.region := by
    simp only [region, RowPacking.box, Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨by linarith [s.width_nonnegative], le_rfl⟩, ⟨by linarith [s.height_nonnegative], le_rfl⟩⟩
  rw [heq] at hrl hru
  rw [← heq] at hsl hsu
  simp only [region, RowPacking.box, Set.mem_prod, Set.mem_Icc] at hrl hru hsl hsu
  exact ⟨by linarith [hrl.1.1, hru.1.2, hsl.1.1, hsu.1.2],
    by linarith [hrl.2.1, hru.2.2, hsl.2.1, hsu.2.2]⟩

theorem semiperimeter_of_region_eq (r s : Rectangle) (heq : r.region = s.region) :
    r.semiperimeter = s.semiperimeter := by
  have h := dimensions_of_region_eq r s heq
  exact congrArg₂ (· + ·) h.1 h.2

theorem semiperimeter_of_box (r : Rectangle) (W H : ℝ) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (x y : ℝ) (swapped : Bool)
    (hgeometry : r.region = AffineBoxes.mapPoint x y swapped '' RowPacking.box 0 0 W H) :
    r.semiperimeter = W + H := by
  let localRect : Rectangle := ⟨0, 0, W, H, hW, hH⟩
  have hmap : r.region = (localRect.map x y swapped).region := by
    rw [map_region]
    exact hgeometry
  rw [semiperimeter_of_region_eq r _ hmap, semiperimeter_map]
  rfl

end Rectangle

namespace State

/-- An arbitrary weighted account of actual rectangles telescopes through
the exact finite refinement. Freshness and injection prevent double counting. -/
theorem weighted_sum_refineFamily {ι : Type*} [Fintype ι] (state : State)
    (parent : PieceId) (hparent : parent ∈ state.active)
    (labels : ι → PieceId) (rectangles : ι → Rectangle) (hinj : Function.Injective labels)
    (hfresh : ∀ i, labels i ∉ state.active.erase parent)
    (weight : PieceId → Rectangle → ℝ) :
    (∑ key ∈ (state.refineFamily parent labels rectangles).active,
      weight key ((state.refineFamily parent labels rectangles).rectangles key)) =
    (∑ key ∈ state.active, weight key (state.rectangles key)) - weight parent (state.rectangles parent) +
      ∑ i, weight (labels i) (rectangles i) := by
  classical
  let next := state.refineFamily parent labels rectangles
  have hdisjoint : Disjoint (state.active.erase parent) (Finset.univ.image labels) := by
    apply Finset.disjoint_left.mpr
    intro key hold hnew
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hnew
    exact hfresh i hold
  have hold : (∑ key ∈ state.active.erase parent, weight key (next.rectangles key)) =
      ∑ key ∈ state.active.erase parent, weight key (state.rectangles key) := by
    apply Finset.sum_congr rfl
    intro key hkey
    have hnot : key ∉ Finset.univ.image labels := fun hnew => Finset.disjoint_left.mp hdisjoint hkey hnew
    simp only [next, refineFamily, refine, if_neg hnot]
  have hnew : (∑ key ∈ Finset.univ.image labels, weight key (next.rectangles key)) =
      ∑ i, weight (labels i) (rectangles i) := by
    rw [Finset.sum_image (fun i hi j hj hij => hinj hij)]
    apply Finset.sum_congr rfl
    intro i hi
    have hmem : labels i ∈ Finset.univ.image labels := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    simp only [next, refineFamily, refine, if_pos hmem, familyRectangles_at state labels rectangles hinj i]
  have herase := Finset.sum_erase_add state.active (fun key => weight key (state.rectangles key)) hparent
  change (∑ key ∈ state.active.erase parent ∪ Finset.univ.image labels, weight key (next.rectangles key)) = _
  rw [Finset.sum_union hdisjoint, hold, hnew]
  linarith

def endpointWeight (key : PieceId) (r : Rectangle) : ℝ :=
  match key with
  | .endpoint _ => r.semiperimeter
  | _ => 0

def endpointSemiperimeter (state : State) : ℝ :=
  ∑ key ∈ state.active, endpointWeight key (state.rectangles key)

theorem endpointWeight_nonnegative (key : PieceId) (r : Rectangle) : 0 ≤ endpointWeight key r := by
  cases key <;> simp only [endpointWeight]
  exacts [le_rfl, le_rfl, le_rfl, r.semiperimeter_nonnegative]

theorem endpointWeight_map (key : PieceId) (r : Rectangle) (x y : ℝ) (swapped : Bool) :
    endpointWeight key (r.map x y swapped) = endpointWeight key r := by
  cases key <;> simp only [endpointWeight, Rectangle.semiperimeter_map]

theorem initial_endpointSemiperimeter (side : ℝ) (hs : 0 ≤ side) :
    (initial side hs).endpointSemiperimeter = 0 := by
  simp [endpointSemiperimeter, initial, endpointWeight]

theorem endpointSemiperimeter_eq_endpointIds (state : State) :
    state.endpointSemiperimeter = ∑ i ∈ PrimaryAreaBounds.endpointIds state,
      ((state.rectangles (.endpoint i)).width + (state.rectangles (.endpoint i)).height) := by
  classical
  have hfilter : state.active.filter (fun key => ∃ n, key = PieceId.endpoint n) =
      (PrimaryAreaBounds.endpointIds state).image PieceId.endpoint := by
    ext key
    cases key <;> simp [PrimaryAreaBounds.mem_endpointIds]
  calc
    _ = ∑ key ∈ state.active.filter (fun key => ∃ n, key = PieceId.endpoint n),
        endpointWeight key (state.rectangles key) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro key hkey hnot
      cases key <;> simp_all [endpointWeight, PrimaryAreaBounds.mem_endpointIds]
    _ = _ := by
      rw [hfilter, Finset.sum_image (fun i hi j hj hij => PieceId.endpoint.inj hij)]
      rfl

end State

namespace RowOperation

theorem endpoint_weight_sum (row : PrescribedRow) (endpointId : ℕ) (x y : ℝ) (swapped : Bool) :
    (∑ tag : Tags row, State.endpointWeight (labels row endpointId tag) (mappedRectangle row x y swapped tag)) =
      row.endpoint + row.H := by
  simp only [mappedRectangle, State.endpointWeight_map]
  have hzero : ∀ tag : Fin row.demand × Bool,
      State.endpointWeight (labels row endpointId (.inl tag)) (localRectangle row (.inl tag)) = 0 := by
    rintro ⟨j, bit⟩
    cases bit <;> rfl
  rw [Fintype.sum_sum_type]
  simp only [hzero, Finset.sum_const_zero, zero_add]
  simp [labels, localRectangle, State.endpointWeight, Rectangle.semiperimeter]

theorem start_endpointSemiperimeter (state : State) (parent : PieceId) (hparent : parent ∈ state.active)
    (row : PrescribedRow) (x y : ℝ) (swapped : Bool) (endpointId : ℕ)
    (hfresh : ∀ tag : Tags row, labels row endpointId tag ∉ state.active.erase parent) :
    (start state parent row x y swapped endpointId).endpointSemiperimeter =
      state.endpointSemiperimeter - State.endpointWeight parent (state.rectangles parent) + row.endpoint + row.H := by
  rw [start, State.endpointSemiperimeter, State.weighted_sum_refineFamily state parent hparent
    _ _ (labels_injective row endpointId) hfresh, endpoint_weight_sum]
  simp only [State.endpointSemiperimeter, add_assoc]

end RowOperation

namespace MainRowOperation

theorem endpoint_weight_sum (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (endpointId : ℕ) (x y : ℝ) (swapped : Bool) :
    (∑ tag : Tags row, State.endpointWeight (labels row endpointId tag)
      (mappedRectangle row longSide hfit x y swapped tag)) = row.endpoint + row.H := by
  simp only [mappedRectangle, State.endpointWeight_map]
  rw [Fintype.sum_sum_type]
  change (∑ tag : RowOperation.Tags row, State.endpointWeight (RowOperation.labels row endpointId tag)
    (RowOperation.localRectangle row tag)) + (∑ _ : Unit, (0 : ℝ)) = row.endpoint + row.H
  rw [Finset.sum_const_zero, add_zero]
  simpa only [RowOperation.mappedRectangle, State.endpointWeight_map] using
    RowOperation.endpoint_weight_sum row endpointId 0 0 false

theorem start_endpointSemiperimeter (state : State) (hprimary : PieceId.primary ∈ state.active)
    (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (endpointId : ℕ)
    (hfresh : ∀ tag : RowOperation.Tags row,
      RowOperation.labels row endpointId tag ∉ state.active.erase .primary) :
    (start state row longSide hfit x y swapped endpointId).endpointSemiperimeter =
      state.endpointSemiperimeter + row.endpoint + row.H := by
  have hfreshAll : ∀ tag : Tags row, labels row endpointId tag ∉ state.active.erase .primary := by
    intro tag
    cases tag with
    | inl tag => exact hfresh tag
    | inr u => simp [labels]
  rw [start, State.endpointSemiperimeter, State.weighted_sum_refineFamily state .primary hprimary
    _ _ (labels_injective row endpointId) hfreshAll, endpoint_weight_sum]
  simp [State.endpointWeight, State.endpointSemiperimeter, add_assoc]

end MainRowOperation

namespace EndpointOperation

theorem endpoint_weight_sum (H e theta : ℝ) (hH : 0 ≤ H) (he : 0 ≤ e) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (leftId rightId : ℕ) (x y : ℝ) (swapped : Bool) :
    (∑ tag : Bool, State.endpointWeight (labels leftId rightId tag)
      ((localRectangle H e theta hH he ht₀ ht₁ tag).map x y swapped)) = 2 * H + e := by
  simp only [State.endpointWeight_map]
  simp only [Fintype.sum_bool, labels, State.endpointWeight, localRectangle, Bool.false_eq_true,
    ↓reduceIte, Rectangle.semiperimeter]
  ring

theorem split_endpointSemiperimeter (state : State) (parent : PieceId) (hparent : parent ∈ state.active)
    (H e theta : ℝ) (hH : 0 ≤ H) (he : 0 ≤ e) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (x y : ℝ) (swapped : Bool) (leftId rightId : ℕ) (hne : leftId ≠ rightId)
    (hfresh : ∀ tag : Bool, labels leftId rightId tag ∉ state.active.erase parent) :
    (split state parent H e theta hH he ht₀ ht₁ x y swapped leftId rightId).endpointSemiperimeter =
      state.endpointSemiperimeter - State.endpointWeight parent (state.rectangles parent) + (2 * H + e) := by
  rw [split, State.endpointSemiperimeter, State.weighted_sum_refineFamily state parent hparent
    _ _ (labels_injective hne) hfresh, endpoint_weight_sum]
  rfl

/-- Splitting a genuine active endpoint increases the waiting-boundary
account by exactly the actual cut height, independent of the split mark. -/
theorem split_endpointSemiperimeter_exact (state : State) (parentId : ℕ)
    (hparent : PieceId.endpoint parentId ∈ state.active)
    (H e theta : ℝ) (hH : 0 ≤ H) (he : 0 ≤ e) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (x y : ℝ) (swapped : Bool) (leftId rightId : ℕ) (hne : leftId ≠ rightId)
    (hfresh : ∀ tag : Bool, labels leftId rightId tag ∉ state.active.erase (.endpoint parentId))
    (hgeometry : (state.rectangles (.endpoint parentId)).region =
      AffineBoxes.mapPoint x y swapped '' RowPacking.box 0 0 e H) :
    (split state (.endpoint parentId) H e theta hH he ht₀ ht₁ x y swapped leftId rightId).endpointSemiperimeter =
      state.endpointSemiperimeter + H := by
  rw [split_endpointSemiperimeter state _ hparent _ _ _ hH he ht₀ ht₁ x y swapped leftId rightId hne hfresh]
  have hparentSum := Rectangle.semiperimeter_of_box _ e H he hH x y swapped hgeometry
  simp only [State.endpointWeight]
  rw [hparentSum]
  ring

end EndpointOperation


namespace RowOperation

theorem start_endpointSemiperimeter_le (state : State) (parent : PieceId) (hparent : parent ∈ state.active)
    (row : PrescribedRow) (x y : ℝ) (swapped : Bool) (endpointId : ℕ)
    (hfresh : ∀ tag : Tags row, labels row endpointId tag ∉ state.active.erase parent)
    (hendpoint : row.endpoint ≤ (1 + Geometry.eta) * row.H) :
    (start state parent row x y swapped endpointId).endpointSemiperimeter ≤
      state.endpointSemiperimeter + (2 + Geometry.eta) * row.H := by
  rw [start_endpointSemiperimeter state parent hparent row x y swapped endpointId hfresh]
  nlinarith [State.endpointWeight_nonnegative parent (state.rectangles parent)]

/-- Processing an endpoint row removes its tile widths from the endpoint
account before the immediate split is charged. -/
theorem start_endpointSemiperimeter_endpoint (state : State) (parentId : ℕ)
    (hparent : PieceId.endpoint parentId ∈ state.active)
    (row : PrescribedRow) (x y : ℝ) (swapped : Bool) (endpointId : ℕ)
    (hfresh : ∀ tag : Tags row, labels row endpointId tag ∉ state.active.erase (.endpoint parentId))
    (hgeometry : (state.rectangles (.endpoint parentId)).region =
      AffineBoxes.mapPoint x y swapped '' RowPacking.rowSet row.W row.H) :
    (start state (.endpoint parentId) row x y swapped endpointId).endpointSemiperimeter =
      state.endpointSemiperimeter - RowPacking.rowOffset (fun j => tileWidth (row.indices j) false) row.demand := by
  have hW : 0 ≤ row.W := (RowPacking.prefix_nonnegative _ (fun j => tileWidth_nonneg _ _) row.demand).trans row.width_fits.le
  have hparentSum := Rectangle.semiperimeter_of_box _ row.W row.H hW row.height_pos.le x y swapped hgeometry
  rw [start_endpointSemiperimeter state _ hparent row x y swapped endpointId hfresh]
  simp only [State.endpointWeight, hparentSum, PrescribedRow.endpoint]
  ring

theorem start_endpointSemiperimeter_endpoint_le (state : State) (parentId : ℕ)
    (hparent : PieceId.endpoint parentId ∈ state.active)
    (row : PrescribedRow) (x y : ℝ) (swapped : Bool) (endpointId : ℕ)
    (hfresh : ∀ tag : Tags row, labels row endpointId tag ∉ state.active.erase (.endpoint parentId))
    (hgeometry : (state.rectangles (.endpoint parentId)).region =
      AffineBoxes.mapPoint x y swapped '' RowPacking.rowSet row.W row.H) :
    (start state (.endpoint parentId) row x y swapped endpointId).endpointSemiperimeter ≤ state.endpointSemiperimeter := by
  rw [start_endpointSemiperimeter_endpoint state parentId hparent row x y swapped endpointId hfresh hgeometry]
  exact sub_le_self _ (RowPacking.prefix_nonnegative _ (fun j => tileWidth_nonneg _ _) row.demand)

end RowOperation

/-- Events of the real geometric execution, with their actual ordinary-row
height and cut-height increments. Coordinates, parent matching and freshness
are included so every event also preserves the true partition validity. -/
inductive EndpointAccountStep : State → State → ℝ → ℝ → Prop
  | principalRow (state : State) (source : ℕ) (hparent : PieceId.principal source ∈ state.active)
      (row : RowOperation.PrescribedRow) (x y : ℝ) (swapped : Bool) (endpointId : ℕ)
      (hfresh : ∀ tag : RowOperation.Tags row,
        RowOperation.labels row endpointId tag ∉ state.active.erase (.principal source))
      (hgeometry : (state.rectangles (.principal source)).region =
        AffineBoxes.mapPoint x y swapped '' RowPacking.rowSet row.W row.H)
      (hendpoint : row.endpoint ≤ (1 + Geometry.eta) * row.H) :
      EndpointAccountStep state (RowOperation.start state (.principal source) row x y swapped endpointId) row.H 0
  | endpointRow (state : State) (parentId : ℕ) (hparent : PieceId.endpoint parentId ∈ state.active)
      (row : RowOperation.PrescribedRow) (x y : ℝ) (swapped : Bool) (endpointId : ℕ)
      (hfresh : ∀ tag : RowOperation.Tags row,
        RowOperation.labels row endpointId tag ∉ state.active.erase (.endpoint parentId))
      (hgeometry : (state.rectangles (.endpoint parentId)).region =
        AffineBoxes.mapPoint x y swapped '' RowPacking.rowSet row.W row.H) :
      EndpointAccountStep state (RowOperation.start state (.endpoint parentId) row x y swapped endpointId) 0 0
  | mainRow (state : State) (hparent : PieceId.primary ∈ state.active)
      (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
      (x y : ℝ) (swapped : Bool) (endpointId : ℕ)
      (hfresh : ∀ tag : RowOperation.Tags row,
        RowOperation.labels row endpointId tag ∉ state.active.erase .primary)
      (hgeometry : (state.rectangles .primary).region =
        AffineBoxes.mapPoint x y swapped '' RowPacking.rowSet row.W longSide)
      (hendpoint : row.endpoint ≤ (1 + Geometry.eta) * row.H) :
      EndpointAccountStep state (MainRowOperation.start state row longSide hfit x y swapped endpointId) row.H 0
  | split (state : State) (parentId : ℕ) (hparent : PieceId.endpoint parentId ∈ state.active)
      (H e theta : ℝ) (hH : 0 ≤ H) (he : 0 ≤ e) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
      (x y : ℝ) (swapped : Bool) (leftId rightId : ℕ) (hne : leftId ≠ rightId)
      (hfresh : ∀ tag : Bool,
        EndpointOperation.labels leftId rightId tag ∉ state.active.erase (.endpoint parentId))
      (hgeometry : (state.rectangles (.endpoint parentId)).region =
        AffineBoxes.mapPoint x y swapped '' RowPacking.box 0 0 e H) :
      EndpointAccountStep state
        (EndpointOperation.split state (.endpoint parentId) H e theta hH he ht₀ ht₁ x y swapped leftId rightId) 0 H

namespace EndpointAccountStep

theorem increments_nonnegative {before after : State} {ordinary cut : ℝ}
    (step : EndpointAccountStep before after ordinary cut) : 0 ≤ ordinary ∧ 0 ≤ cut := by
  cases step with
  | principalRow source hparent row x y swapped endpointId hfresh hgeometry hendpoint =>
      exact ⟨row.height_pos.le, le_rfl⟩
  | endpointRow => exact ⟨le_rfl, le_rfl⟩
  | mainRow hparent row longSide hfit x y swapped endpointId hfresh hgeometry hendpoint =>
      exact ⟨row.height_pos.le, le_rfl⟩
  | split parentId hparent H e theta hH he ht₀ ht₁ x y swapped leftId rightId hne hfresh hgeometry =>
      exact ⟨le_rfl, hH⟩

theorem preserves_valid {before after : State} {ordinary cut side : ℝ}
    (step : EndpointAccountStep before after ordinary cut) (h : before.Valid side) : after.Valid side := by
  cases step with
  | principalRow source hparent row x y swapped endpointId hfresh hgeometry hendpoint =>
      exact RowOperation.start_valid h _ hparent row x y swapped endpointId hgeometry hfresh
  | endpointRow parentId hparent row x y swapped endpointId hfresh hgeometry =>
      exact RowOperation.start_valid h _ hparent row x y swapped endpointId hgeometry hfresh
  | mainRow hparent row longSide hfit x y swapped endpointId hfresh hgeometry hendpoint =>
      exact MainRowOperation.start_valid h hparent row longSide hfit x y swapped endpointId hgeometry hfresh
  | split parentId hparent H e theta hH he ht₀ ht₁ x y swapped leftId rightId hne hfresh hgeometry =>
      exact EndpointOperation.split_valid h _ hparent cut e theta hH he ht₀ ht₁ x y swapped leftId rightId hne hgeometry hfresh

theorem semiperimeter_increment {before after : State} {ordinary cut : ℝ}
    (step : EndpointAccountStep before after ordinary cut) :
    after.endpointSemiperimeter ≤ before.endpointSemiperimeter + (2 + Geometry.eta) * ordinary + cut := by
  cases step with
  | principalRow source hparent row x y swapped endpointId hfresh hgeometry hendpoint =>
      simpa only [add_zero] using RowOperation.start_endpointSemiperimeter_le before _ hparent row x y swapped endpointId hfresh hendpoint
  | endpointRow parentId hparent row x y swapped endpointId hfresh hgeometry =>
      simpa only [mul_zero, add_zero] using RowOperation.start_endpointSemiperimeter_endpoint_le before parentId hparent row x y swapped endpointId hfresh hgeometry
  | mainRow hparent row longSide hfit x y swapped endpointId hfresh hgeometry hendpoint =>
      rw [MainRowOperation.start_endpointSemiperimeter before hparent row longSide hfit x y swapped endpointId hfresh]
      nlinarith
  | split parentId hparent H e theta hH he ht₀ ht₁ x y swapped leftId rightId hne hfresh hgeometry =>
      rw [EndpointOperation.split_endpointSemiperimeter_exact before parentId hparent cut e theta hH he ht₀ ht₁
        x y swapped leftId rightId hne hfresh hgeometry]
      simp only [mul_zero, add_zero, le_refl]

end EndpointAccountStep

/-- A finite execution stores sums by adding the actual increments of its
actual events. No budget conclusion is imposed as a field or constructor. -/
inductive EndpointAccountTrace (initial : State) : State → ℝ → ℝ → Prop
  | initial : EndpointAccountTrace initial initial 0 0
  | step {before after : State} {ordinary cut ordinaryIncrement cutIncrement : ℝ}
      (trace : EndpointAccountTrace initial before ordinary cut)
      (event : EndpointAccountStep before after ordinaryIncrement cutIncrement) :
      EndpointAccountTrace initial after (ordinary + ordinaryIncrement) (cut + cutIncrement)

namespace EndpointAccountTrace

theorem accounts_nonnegative {initial state : State} {ordinary cut : ℝ}
    (trace : EndpointAccountTrace initial state ordinary cut) : 0 ≤ ordinary ∧ 0 ≤ cut := by
  induction trace with
  | initial => exact ⟨le_rfl, le_rfl⟩
  | step trace event ih =>
      exact ⟨add_nonneg ih.1 event.increments_nonnegative.1, add_nonneg ih.2 event.increments_nonnegative.2⟩

theorem preserves_valid {initial state : State} {ordinary cut side : ℝ}
    (trace : EndpointAccountTrace initial state ordinary cut) (h : initial.Valid side) : state.Valid side := by
  induction trace with
  | initial => exact h
  | step trace event ih => exact event.preserves_valid ih

theorem semiperimeter_bound {initial state : State} {ordinary cut : ℝ}
    (trace : EndpointAccountTrace initial state ordinary cut) :
    state.endpointSemiperimeter ≤ initial.endpointSemiperimeter + (2 + Geometry.eta) * ordinary + cut := by
  induction trace with
  | initial => simp
  | step trace event ih => nlinarith [event.semiperimeter_increment]

/-- The account is the exact current waiting-endpoint sum used in the area
bootstrap. This conclusion holds at intermediate row/split stages too. -/
theorem square_endpoint_bound {side : ℝ} (hs : 0 ≤ side) {state : State} {ordinary cut : ℝ}
    (trace : EndpointAccountTrace (State.initial side hs) state ordinary cut) :
    (∑ i ∈ PrimaryAreaBounds.endpointIds state,
      ((state.rectangles (.endpoint i)).width + (state.rectangles (.endpoint i)).height)) ≤
      (2 + Geometry.eta) * ordinary + cut := by
  have h := trace.semiperimeter_bound
  rw [State.initial_endpointSemiperimeter, zero_add, State.endpointSemiperimeter_eq_endpointIds] at h
  exact h

/-- Once the independently proved endpoint-history cut bound is connected
to the execution counter, the actual state satisfies the paper's constant
`55`. The trace itself does not assume that cut bound. -/
theorem square_endpoint_bound_of_cut_budget {side : ℝ} (hs : 0 ≤ side) {state : State} {ordinary cut : ℝ}
    (trace : EndpointAccountTrace (State.initial side hs) state ordinary cut)
    (hcut : cut ≤ 18 * ordinary) :
    (∑ i ∈ PrimaryAreaBounds.endpointIds state,
      ((state.rectangles (.endpoint i)).width + (state.rectangles (.endpoint i)).height)) ≤ 55 * ordinary := by
  have h := trace.square_endpoint_bound hs
  have ho := trace.accounts_nonnegative.1
  dsimp [Geometry.eta] at h
  nlinarith

end EndpointAccountTrace

end

end TailPacking.PackingState
