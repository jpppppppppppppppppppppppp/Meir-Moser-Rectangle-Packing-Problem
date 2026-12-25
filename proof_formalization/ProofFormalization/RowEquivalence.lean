import ProofFormalization.MainCommit

/-!
# Extensionality on the finite prefix actually used by a row

Two prescribed rows may have different unused index-function tails. The
actual geometry and physical commits depend only on their finite prefixes.
-/

namespace TailPacking.PackingState.Rectangle

theorem eq_of_fields (left right : Rectangle) (hx : left.x = right.x) (hy : left.y = right.y)
    (hw : left.width = right.width) (hh : left.height = right.height) : left = right := by
  cases left
  cases right
  cases hx
  cases hy
  cases hw
  cases hh
  rfl

end TailPacking.PackingState.Rectangle

namespace TailPacking.PackingState.RowOperation.PrescribedRow

noncomputable section

structure PrefixEq (left right : PrescribedRow) : Prop where
  width : left.W = right.W
  height : left.H = right.H
  demand : left.demand = right.demand
  indices : ∀ j < left.demand, left.indices j = right.indices j

namespace PrefixEq

theorem refl (row : PrescribedRow) : PrefixEq row row := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

theorem symm {left right : PrescribedRow} (h : PrefixEq left right) : PrefixEq right left := by
  refine ⟨h.width.symm, h.height.symm, h.demand.symm, ?_⟩
  intro j hj
  exact (h.indices j (h.demand.symm ▸ hj)).symm

theorem trans {left middle right : PrescribedRow} (h : PrefixEq left middle) (h' : PrefixEq middle right) :
    PrefixEq left right := by
  refine ⟨h.width.trans h'.width, h.height.trans h'.height, h.demand.trans h'.demand, ?_⟩
  intro j hj
  exact (h.indices j hj).trans (h'.indices j (h.demand ▸ hj))

theorem offset {left right : PrescribedRow} (h : PrefixEq left right) (n : ℕ) (hn : n ≤ left.demand) :
    RowPacking.rowOffset (fun j => tileWidth (left.indices j) false) n =
      RowPacking.rowOffset (fun j => tileWidth (right.indices j) false) n := by
  apply Finset.sum_congr rfl
  intro j hj
  exact congrArg (fun i => tileWidth i false) (h.indices j (lt_of_lt_of_le (Finset.mem_range.mp hj) hn))

theorem endpoint {left right : PrescribedRow} (h : PrefixEq left right) : left.endpoint = right.endpoint := by
  unfold PrescribedRow.endpoint
  rw [h.width, h.offset left.demand le_rfl, h.demand]

theorem members {left right : PrescribedRow} (h : PrefixEq left right) :
    Scheduling.rowMembers left = Scheduling.rowMembers right := by
  unfold Scheduling.rowMembers
  have himage : (Finset.range left.demand).image left.indices = (Finset.range left.demand).image right.indices := by
    apply Finset.image_congr
    intro j hj
    exact h.indices j (Finset.mem_range.mp hj)
  rw [himage, h.demand]

theorem terminalOrigin {left right : PrescribedRow} (h : PrefixEq left right)
    (x y : ℝ) (swapped : Bool) :
    RowOperation.terminalOrigin left x y swapped = RowOperation.terminalOrigin right x y swapped := by
  unfold RowOperation.terminalOrigin
  rw [h.offset left.demand le_rfl, h.demand]

end PrefixEq

end

end TailPacking.PackingState.RowOperation.PrescribedRow

namespace TailPacking.PackingState.RowOperation

noncomputable section

theorem finite_data_heq_of_prefix {left right : PrescribedRow}
    (h : PrescribedRow.PrefixEq left right) (endpointId : ℕ) :
    HEq (labels left endpointId) (labels right endpointId) ∧ HEq (localRectangle left) (localRectangle right) := by
  rcases left with ⟨W, H, k, indices, hH, hinj, hheight, hfits⟩
  rcases right with ⟨W', H', k', indices', hH', hinj', hheight', hfits'⟩
  rcases h with ⟨hW, hHH, hk, hi⟩
  dsimp only at hW hHH hk hi
  subst W'
  subst H'
  subst k'
  let left : PrescribedRow := ⟨W, H, k, indices, hH, hinj, hheight, hfits⟩
  let right : PrescribedRow := ⟨W, H, k, indices', hH', hinj', hheight', hfits'⟩
  have hp : PrescribedRow.PrefixEq left right := ⟨rfl, rfl, rfl, hi⟩
  have hl : labels left endpointId = labels right endpointId := by
    funext tag
    rcases tag with ⟨j, bit⟩ | u
    · cases bit <;> simp [labels, left, right, hi j j.isLt]
    · rfl
  have hr : localRectangle left = localRectangle right := by
    funext tag
    rcases tag with ⟨j, bit⟩ | u
    · have hoff := hp.offset j (Nat.le_of_lt j.isLt)
      change RowPacking.rowOffset (fun i => tileWidth (indices i) false) j =
        RowPacking.rowOffset (fun i => tileWidth (indices' i) false) j at hoff
      cases bit <;> apply Rectangle.eq_of_fields <;> simp only [localRectangle, left, right, hi j j.isLt, hoff]
    · exact Rectangle.eq_of_fields _ _ (hp.offset k le_rfl) rfl hp.endpoint rfl
  exact ⟨heq_of_eq hl, heq_of_eq hr⟩

theorem start_eq_of_prefix (state : State) (parent : PieceId) {left right : PrescribedRow}
    (h : PrescribedRow.PrefixEq left right) (x y : ℝ) (swapped : Bool) (endpointId : ℕ) :
    start state parent left x y swapped endpointId = start state parent right x y swapped endpointId := by
  rcases left with ⟨W, H, k, indices, hH, hinj, hheight, hfits⟩
  rcases right with ⟨W', H', k', indices', hH', hinj', hheight', hfits'⟩
  have hcopy := h
  obtain ⟨hW, hHH, hk, hi⟩ := h
  dsimp only at hW hHH hk hi
  subst W'
  subst H'
  subst k'
  obtain ⟨hl, hr⟩ := finite_data_heq_of_prefix hcopy endpointId
  have hlabels := eq_of_heq hl
  have hrectangles := eq_of_heq hr
  unfold start mappedRectangle
  rw [hlabels, hrectangles]

end

end TailPacking.PackingState.RowOperation

namespace TailPacking.PackingState.MainRowOperation

noncomputable section

theorem start_eq_of_prefix (state : State) {left right : RowOperation.PrescribedRow}
    (h : RowOperation.PrescribedRow.PrefixEq left right) (longSide : ℝ)
    (hfitLeft : left.H ≤ longSide) (hfitRight : right.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (endpointId : ℕ) :
    start state left longSide hfitLeft x y swapped endpointId =
      start state right longSide hfitRight x y swapped endpointId := by
  rcases left with ⟨W, H, k, indices, hH, hinj, hheight, hfits⟩
  rcases right with ⟨W', H', k', indices', hH', hinj', hheight', hfits'⟩
  have hcopy := h
  obtain ⟨hW, hHH, hk, hi⟩ := h
  dsimp only at hW hHH hk hi
  subst W'
  subst H'
  subst k'
  let left : RowOperation.PrescribedRow := ⟨W, H, k, indices, hH, hinj, hheight, hfits⟩
  let right : RowOperation.PrescribedRow := ⟨W, H, k, indices', hH', hinj', hheight', hfits'⟩
  obtain ⟨hl, hr⟩ := RowOperation.finite_data_heq_of_prefix hcopy endpointId
  have hlabels : RowOperation.labels left endpointId = RowOperation.labels right endpointId := eq_of_heq hl
  have hrectangles : RowOperation.localRectangle left = RowOperation.localRectangle right := eq_of_heq hr
  have hlMain : labels left endpointId = labels right endpointId := by
    funext tag
    cases tag with
    | inl i => exact congrFun hlabels i
    | inr u => rfl
  have hrMain : mappedRectangle left longSide hfitLeft x y swapped =
      mappedRectangle right longSide hfitRight x y swapped := by
    funext tag
    cases tag with
    | inl i => exact congrArg (fun r : Rectangle => r.map x y swapped) (congrFun hrectangles i)
    | inr u => rfl
  change state.refineFamily .primary (labels left endpointId) (mappedRectangle left longSide hfitLeft x y swapped) =
    state.refineFamily .primary (labels right endpointId) (mappedRectangle right longSide hfitRight x y swapped)
  rw [hlMain, hrMain]

end

end TailPacking.PackingState.MainRowOperation

namespace TailPacking.PackingState

noncomputable section

theorem splitPlacedTerminal_eq_of_prefix (state : State) (forbidden : Finset PieceId) (terminalId : ℕ)
    {left right : RowOperation.PrescribedRow} (h : RowOperation.PrescribedRow.PrefixEq left right)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) :
    splitPlacedTerminal state forbidden terminalId left x y swapped theta ht₀ ht₁ =
      splitPlacedTerminal state forbidden terminalId right x y swapped theta ht₀ ht₁ := by
  unfold splitPlacedTerminal
  simp only [h.height, h.endpoint, h.terminalOrigin x y swapped]

namespace RowOperation

theorem startAvoiding_eq_of_prefix (state : State) (forbidden : Finset PieceId) (parent : PieceId)
    {left right : PrescribedRow} (h : PrescribedRow.PrefixEq left right) (x y : ℝ) (swapped : Bool) :
    startAvoiding state forbidden parent left x y swapped = startAvoiding state forbidden parent right x y swapped :=
  start_eq_of_prefix state parent h x y swapped _

theorem startAndSplit_eq_of_prefix (state : State) (forbidden : Finset PieceId) (parent : PieceId)
    {left right : PrescribedRow} (h : PrescribedRow.PrefixEq left right)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) :
    startAndSplit state forbidden parent left x y swapped theta ht₀ ht₁ =
      startAndSplit state forbidden parent right x y swapped theta ht₀ ht₁ := by
  unfold startAndSplit
  rw [startAvoiding_eq_of_prefix state forbidden parent h x y swapped]
  exact splitPlacedTerminal_eq_of_prefix _ forbidden _ h x y swapped theta ht₀ ht₁

end RowOperation

namespace MainRowOperation

theorem startAvoiding_eq_of_prefix (state : State) (forbidden : Finset PieceId)
    {left right : RowOperation.PrescribedRow} (h : RowOperation.PrescribedRow.PrefixEq left right)
    (longSide : ℝ) (hfitLeft : left.H ≤ longSide) (hfitRight : right.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) :
    startAvoiding state forbidden left longSide hfitLeft x y swapped =
      startAvoiding state forbidden right longSide hfitRight x y swapped :=
  start_eq_of_prefix state h longSide hfitLeft hfitRight x y swapped _

theorem startAndSplit_eq_of_prefix (state : State) (forbidden : Finset PieceId)
    {left right : RowOperation.PrescribedRow} (h : RowOperation.PrescribedRow.PrefixEq left right)
    (longSide : ℝ) (hfitLeft : left.H ≤ longSide) (hfitRight : right.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) :
    startAndSplit state forbidden left longSide hfitLeft x y swapped theta ht₀ ht₁ =
      startAndSplit state forbidden right longSide hfitRight x y swapped theta ht₀ ht₁ := by
  unfold startAndSplit
  rw [startAvoiding_eq_of_prefix state forbidden h longSide hfitLeft hfitRight x y swapped]
  exact splitPlacedTerminal_eq_of_prefix _ forbidden _ h x y swapped theta ht₀ ht₁

end MainRowOperation

end

end TailPacking.PackingState

namespace TailPacking.Physical.State

open PackingState

noncomputable section

theorem inheritedGeometry_eq_of_prefix (state : Physical.State) (parent : PieceId)
    {left right : RowOperation.PrescribedRow} (h : RowOperation.PrescribedRow.PrefixEq left right)
    (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) :
    state.inheritedGeometry parent left theta ht₀ ht₁ = state.inheritedGeometry parent right theta ht₀ ht₁ :=
  RowOperation.startAndSplit_eq_of_prefix state.geometry state.registry.registered parent h _ _ _ theta ht₀ ht₁

theorem commitInherited_eq_of_prefix (state : Physical.State) (parent : PieceId)
    {left right : RowOperation.PrescribedRow} (h : RowOperation.PrescribedRow.PrefixEq left right)
    (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) :
    state.commitInherited parent left theta ht₀ ht₁ = state.commitInherited parent right theta ht₀ ht₁ := by
  unfold commitInherited
  rw [inheritedGeometry_eq_of_prefix state parent h theta ht₀ ht₁]

theorem mainGeometry_eq_of_prefix (state : Physical.State)
    {left right : RowOperation.PrescribedRow} (h : RowOperation.PrescribedRow.PrefixEq left right)
    (hfitLeft : left.H ≤ (state.geometry.rectangles .primary).longSide)
    (hfitRight : right.H ≤ (state.geometry.rectangles .primary).longSide)
    (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) :
    state.mainGeometry left hfitLeft theta ht₀ ht₁ = state.mainGeometry right hfitRight theta ht₀ ht₁ :=
  MainRowOperation.startAndSplit_eq_of_prefix state.geometry state.registry.registered h _ hfitLeft hfitRight _ _ _ theta ht₀ ht₁

theorem commitMain_eq_of_prefix (state : Physical.State)
    {left right : RowOperation.PrescribedRow} (h : RowOperation.PrescribedRow.PrefixEq left right)
    (hfitLeft : left.H ≤ (state.geometry.rectangles .primary).longSide)
    (hfitRight : right.H ≤ (state.geometry.rectangles .primary).longSide)
    (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) (nextMain : ℕ) :
    state.commitMain left hfitLeft theta ht₀ ht₁ nextMain = state.commitMain right hfitRight theta ht₀ ht₁ nextMain := by
  unfold commitMain
  rw [mainGeometry_eq_of_prefix state h hfitLeft hfitRight theta ht₀ ht₁, h.members]

end

end TailPacking.Physical.State
