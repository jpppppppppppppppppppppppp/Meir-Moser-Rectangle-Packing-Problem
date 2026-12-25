import ProofFormalization.JobGeometry

/-!
# Source tracking and actual fresh labels

Every principal source is accompanied by its tile in the actual active
partition. This invariant removes principal-label conflicts whenever a
new row's allocated tile indices are unused. Fresh endpoint identifiers are
constructed from the finite active state.
-/

namespace TailPacking.PackingState

open Set

noncomputable section

namespace State

def SourceTracked (state : State) : Prop :=
  ∀ n, PieceId.principal n ∈ state.active → PieceId.tile n ∈ state.active

theorem initial_sourceTracked (side : ℝ) (hs : 0 ≤ side) : (initial side hs).SourceTracked := by
  intro n hn
  simp [initial] at hn

theorem refineFamily_sourceTracked {ι : Type*} [Fintype ι] {state : State}
    (h : state.SourceTracked) (parent : PieceId) (hparent : ∀ n, parent ≠ .tile n)
    (labels : ι → PieceId) (rectangles : ι → Rectangle)
    (hnew : ∀ i n, labels i = .principal n → ∃ j, labels j = .tile n) :
    (state.refineFamily parent labels rectangles).SourceTracked := by
  classical
  intro n hn
  change PieceId.principal n ∈ state.active.erase parent ∪ Finset.univ.image labels at hn
  rcases Finset.mem_union.mp hn with hold | hnewmem
  · have htile := h n (Finset.mem_of_mem_erase hold)
    change PieceId.tile n ∈ state.active.erase parent ∪ Finset.univ.image labels
    exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(hparent n).symm, htile⟩)
  · obtain ⟨i, hi, hieq⟩ := Finset.mem_image.mp hnewmem
    obtain ⟨j, hjeq⟩ := hnew i n hieq
    rw [← hjeq]
    exact refineFamily_new_label state parent labels rectangles j

def endpointCode : PieceId → ℕ
  | .endpoint n => n
  | _ => 0

def freshEndpoint (state : State) : ℕ := state.active.sup endpointCode + 1

theorem freshEndpoint_unused (state : State) (offset : ℕ) :
    PieceId.endpoint (state.freshEndpoint + offset) ∉ state.active := by
  intro hmem
  have hbound := Finset.le_sup (f := endpointCode) hmem
  change state.active.sup endpointCode + 1 + offset ≤ state.active.sup endpointCode at hbound
  omega

theorem SourceTracked.principal_unused {state : State} (h : state.SourceTracked) {n : ℕ}
    (htile : PieceId.tile n ∉ state.active) : PieceId.principal n ∉ state.active :=
  fun hprincipal => htile (h n hprincipal)

theorem SourceTracked.principal_not_before {state : State} (h : state.SourceTracked) {m : ℕ}
    (hindices : state.NoEarlierTiles m) {n : ℕ} (hn : PieceId.principal n ∈ state.active) : m ≤ n :=
  hindices n (h n hn)

end State

namespace RowOperation

theorem start_sourceTracked {state : State} (h : state.SourceTracked) (parent : PieceId)
    (hparent : ∀ n, parent ≠ .tile n) (row : PrescribedRow)
    (x y : ℝ) (swapped : Bool) (endpointId : ℕ) :
    (start state parent row x y swapped endpointId).SourceTracked := by
  apply State.refineFamily_sourceTracked h parent hparent
  intro tag n hlabel
  cases tag with
  | inl tag =>
      rcases tag with ⟨j, bit⟩
      cases bit with
      | false => exact ⟨Sum.inl (j, true), congrArg PieceId.tile (PieceId.principal.inj hlabel)⟩
      | true => cases hlabel
  | inr u => cases hlabel

theorem fresh_labels {state : State} (h : state.SourceTracked) (parent : PieceId) (row : PrescribedRow)
    (hunused : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ state.active) :
    ∀ tag : Tags row, labels row state.freshEndpoint tag ∉ state.active.erase parent := by
  intro tag hmem
  have hactive := Finset.mem_of_mem_erase hmem
  cases tag with
  | inl tag =>
      rcases tag with ⟨j, bit⟩
      cases bit with
      | false => exact h.principal_unused (hunused j j.isLt) hactive
      | true => exact hunused j j.isLt hactive
  | inr u => exact state.freshEndpoint_unused 0 (by simpa only [Nat.add_zero] using hactive)

def startFresh (state : State) (parent : PieceId) (row : PrescribedRow)
    (x y : ℝ) (swapped : Bool) : State :=
  start state parent row x y swapped state.freshEndpoint

/-- The endpoint identifier and all principal-label freshness conditions
are now derived. Allocation only needs to supply genuinely unused tile indices. -/
theorem startFresh_valid {side : ℝ} {state : State} (hvalid : state.Valid side)
    (htracked : state.SourceTracked) (parent : PieceId) (hparent : parent ∈ state.active)
    (row : PrescribedRow) (x y : ℝ) (swapped : Bool)
    (hgeometry : (state.rectangles parent).region =
      AffineBoxes.mapPoint x y swapped '' RowPacking.rowSet row.W row.H)
    (hunused : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ state.active) :
    (startFresh state parent row x y swapped).Valid side :=
  start_valid hvalid parent hparent row x y swapped state.freshEndpoint hgeometry
    (fresh_labels htracked parent row hunused)

end RowOperation

namespace MainRowOperation

theorem start_sourceTracked {state : State} (h : state.SourceTracked)
    (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (endpointId : ℕ) :
    (start state row longSide hfit x y swapped endpointId).SourceTracked := by
  apply State.refineFamily_sourceTracked h .primary (by intro n; simp)
  intro tag n hlabel
  cases tag with
  | inl tag =>
      cases tag with
      | inl tag =>
          rcases tag with ⟨j, bit⟩
          cases bit with
          | false => exact ⟨Sum.inl (Sum.inl (j, true)), congrArg PieceId.tile (PieceId.principal.inj hlabel)⟩
          | true => cases hlabel
      | inr u => cases hlabel
  | inr u => cases hlabel

def startFresh (state : State) (row : RowOperation.PrescribedRow) (longSide : ℝ)
    (hfit : row.H ≤ longSide) (x y : ℝ) (swapped : Bool) : State :=
  start state row longSide hfit x y swapped state.freshEndpoint

theorem startFresh_valid {side : ℝ} {state : State} (hvalid : state.Valid side)
    (htracked : state.SourceTracked) (hprimary : PieceId.primary ∈ state.active)
    (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool)
    (hgeometry : (state.rectangles .primary).region =
      AffineBoxes.mapPoint x y swapped '' RowPacking.rowSet row.W longSide)
    (hunused : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ state.active) :
    (startFresh state row longSide hfit x y swapped).Valid side :=
  start_valid hvalid hprimary row longSide hfit x y swapped state.freshEndpoint hgeometry
    (RowOperation.fresh_labels htracked .primary row hunused)

end MainRowOperation

namespace EndpointOperation

theorem split_sourceTracked {state : State} (h : state.SourceTracked) (parent : PieceId)
    (hparent : ∀ n, parent ≠ .tile n)
    (H e theta : ℝ) (hH : 0 ≤ H) (he : 0 ≤ e) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (x y : ℝ) (swapped : Bool) (leftId rightId : ℕ) :
    (split state parent H e theta hH he ht₀ ht₁ x y swapped leftId rightId).SourceTracked := by
  apply State.refineFamily_sourceTracked h parent hparent
  intro tag n hlabel
  cases hlabel

def splitFresh (state : State) (parent : PieceId) (H e theta : ℝ)
    (hH : 0 ≤ H) (he : 0 ≤ e) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (x y : ℝ) (swapped : Bool) : State :=
  split state parent H e theta hH he ht₀ ht₁ x y swapped state.freshEndpoint (state.freshEndpoint + 1)

theorem splitFresh_valid {side : ℝ} {state : State} (hvalid : state.Valid side)
    (parent : PieceId) (hparent : parent ∈ state.active)
    (H e theta : ℝ) (hH : 0 ≤ H) (he : 0 ≤ e) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (x y : ℝ) (swapped : Bool)
    (hgeometry : (state.rectangles parent).region =
      AffineBoxes.mapPoint x y swapped '' RowPacking.box 0 0 e H) :
    (splitFresh state parent H e theta hH he ht₀ ht₁ x y swapped).Valid side := by
  apply split_valid hvalid parent hparent H e theta hH he ht₀ ht₁ x y swapped
    state.freshEndpoint (state.freshEndpoint + 1) (by omega) hgeometry
  intro tag hmem
  have hactive := Finset.mem_of_mem_erase hmem
  cases tag with
  | false => exact state.freshEndpoint_unused 0 (by simpa only [labels, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using hactive)
  | true => exact state.freshEndpoint_unused 1 hactive

end EndpointOperation


namespace PieceId

theorem IsJob.ne_tile {parent : PieceId} (h : parent.IsJob) (n : ℕ) : parent ≠ .tile n := by
  cases parent <;> simp_all [IsJob]

end PieceId

namespace State

theorem refineFamily_tile_mem_iff {ι : Type*} [Fintype ι] (state : State)
    (parent : PieceId) (hparent : ∀ n, parent ≠ .tile n)
    (labels : ι → PieceId) (rectangles : ι → Rectangle) (n : ℕ) :
    PieceId.tile n ∈ (state.refineFamily parent labels rectangles).active ↔
      PieceId.tile n ∈ state.active ∨ ∃ i, labels i = .tile n := by
  classical
  simp only [refineFamily, refine, Finset.mem_union, Finset.mem_erase, Finset.mem_image,
    Finset.mem_univ, true_and, ne_eq, (hparent n).symm, not_false_eq_true]

end State

namespace RowOperation

theorem start_tile_mem_iff (state : State) (parent : PieceId) (hparent : parent.IsJob)
    (row : PrescribedRow) (x y : ℝ) (swapped : Bool) (endpointId n : ℕ) :
    PieceId.tile n ∈ (start state parent row x y swapped endpointId).active ↔
      PieceId.tile n ∈ state.active ∨ ∃ j : Fin row.demand, row.indices j = n := by
  rw [start, State.refineFamily_tile_mem_iff state parent hparent.ne_tile]
  apply or_congr_right
  constructor
  · rintro ⟨tag, htag⟩
    cases tag with
    | inl tag =>
        rcases tag with ⟨j, bit⟩
        cases bit with
        | false => cases htag
        | true => exact ⟨j, PieceId.tile.inj htag⟩
    | inr u => cases htag
  · rintro ⟨j, hj⟩
    exact ⟨Sum.inl (j, true), congrArg PieceId.tile hj⟩

end RowOperation

namespace MainRowOperation

theorem start_tile_mem_iff (state : State) (row : RowOperation.PrescribedRow)
    (longSide : ℝ) (hfit : row.H ≤ longSide) (x y : ℝ) (swapped : Bool) (endpointId n : ℕ) :
    PieceId.tile n ∈ (start state row longSide hfit x y swapped endpointId).active ↔
      PieceId.tile n ∈ state.active ∨ ∃ j : Fin row.demand, row.indices j = n := by
  rw [start, State.refineFamily_tile_mem_iff state .primary (by intro n; simp)]
  apply or_congr_right
  constructor
  · rintro ⟨tag, htag⟩
    cases tag with
    | inl tag =>
        cases tag with
        | inl tag =>
            rcases tag with ⟨j, bit⟩
            cases bit with
            | false => cases htag
            | true => exact ⟨j, PieceId.tile.inj htag⟩
        | inr u => cases htag
    | inr u => cases htag
  · rintro ⟨j, hj⟩
    exact ⟨Sum.inl (Sum.inl (j, true)), congrArg PieceId.tile hj⟩

end MainRowOperation

namespace EndpointOperation

theorem split_tile_mem_iff (state : State) (parent : PieceId) (hparent : parent.IsJob)
    (H e theta : ℝ) (hH : 0 ≤ H) (he : 0 ≤ e) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (x y : ℝ) (swapped : Bool) (leftId rightId n : ℕ) :
    PieceId.tile n ∈ (split state parent H e theta hH he ht₀ ht₁ x y swapped leftId rightId).active ↔
      PieceId.tile n ∈ state.active := by
  rw [split, State.refineFamily_tile_mem_iff state parent hparent.ne_tile]
  simp only [labels, reduceCtorEq, exists_false, or_false]

end EndpointOperation


/-- The protocol keeps registry labels after their rectangles have vanished.
Its forbidden set must therefore be allowed to exceed the active partition. -/
def freshEndpointId (forbidden : Finset PieceId) : ℕ := forbidden.sup State.endpointCode + 1

theorem freshEndpointId_unused (forbidden : Finset PieceId) (offset : ℕ) :
    PieceId.endpoint (freshEndpointId forbidden + offset) ∉ forbidden := by
  intro hmem
  have hbound := Finset.le_sup (f := State.endpointCode) hmem
  change forbidden.sup State.endpointCode + 1 + offset ≤ forbidden.sup State.endpointCode at hbound
  omega

namespace State

def freshEndpointAvoiding (state : State) (forbidden : Finset PieceId) : ℕ :=
  freshEndpointId (state.active ∪ forbidden)

theorem freshEndpointAvoiding_unused (state : State) (forbidden : Finset PieceId) (offset : ℕ) :
    PieceId.endpoint (state.freshEndpointAvoiding forbidden + offset) ∉ state.active ∧
      PieceId.endpoint (state.freshEndpointAvoiding forbidden + offset) ∉ forbidden := by
  have h := freshEndpointId_unused (state.active ∪ forbidden) offset
  exact ⟨fun hmem => h (Finset.mem_union_left _ hmem), fun hmem => h (Finset.mem_union_right _ hmem)⟩

end State

namespace RowOperation

theorem fresh_labels_of_endpoint_unused {state : State} (h : state.SourceTracked)
    (parent : PieceId) (row : PrescribedRow) (endpointId : ℕ)
    (hendpoint : PieceId.endpoint endpointId ∉ state.active)
    (hunused : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ state.active) :
    ∀ tag : Tags row, labels row endpointId tag ∉ state.active.erase parent := by
  intro tag hmem
  have hactive := Finset.mem_of_mem_erase hmem
  cases tag with
  | inl tag =>
      rcases tag with ⟨j, bit⟩
      cases bit with
      | false => exact h.principal_unused (hunused j j.isLt) hactive
      | true => exact hunused j j.isLt hactive
  | inr u => exact hendpoint hactive

def startAvoiding (state : State) (forbidden : Finset PieceId) (parent : PieceId) (row : PrescribedRow)
    (x y : ℝ) (swapped : Bool) : State :=
  start state parent row x y swapped (state.freshEndpointAvoiding forbidden)

theorem startAvoiding_valid {side : ℝ} {state : State} (hvalid : state.Valid side)
    (htracked : state.SourceTracked) (forbidden : Finset PieceId)
    (parent : PieceId) (hparent : parent ∈ state.active) (row : PrescribedRow) (x y : ℝ) (swapped : Bool)
    (hgeometry : (state.rectangles parent).region =
      AffineBoxes.mapPoint x y swapped '' RowPacking.rowSet row.W row.H)
    (hunused : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ state.active) :
    (startAvoiding state forbidden parent row x y swapped).Valid side := by
  apply start_valid hvalid parent hparent row x y swapped _ hgeometry
  apply fresh_labels_of_endpoint_unused htracked parent row _ _ hunused
  simpa only [Nat.add_zero] using (state.freshEndpointAvoiding_unused forbidden 0).1

end RowOperation

namespace MainRowOperation

def startAvoiding (state : State) (forbidden : Finset PieceId) (row : RowOperation.PrescribedRow)
    (longSide : ℝ) (hfit : row.H ≤ longSide) (x y : ℝ) (swapped : Bool) : State :=
  start state row longSide hfit x y swapped (state.freshEndpointAvoiding forbidden)

theorem startAvoiding_valid {side : ℝ} {state : State} (hvalid : state.Valid side)
    (htracked : state.SourceTracked) (forbidden : Finset PieceId) (hprimary : PieceId.primary ∈ state.active)
    (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool)
    (hgeometry : (state.rectangles .primary).region =
      AffineBoxes.mapPoint x y swapped '' RowPacking.rowSet row.W longSide)
    (hunused : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ state.active) :
    (startAvoiding state forbidden row longSide hfit x y swapped).Valid side := by
  apply start_valid hvalid hprimary row longSide hfit x y swapped _ hgeometry
  apply RowOperation.fresh_labels_of_endpoint_unused htracked .primary row _ _ hunused
  simpa only [Nat.add_zero] using (state.freshEndpointAvoiding_unused forbidden 0).1

end MainRowOperation

namespace EndpointOperation

def splitAvoiding (state : State) (forbidden : Finset PieceId) (parent : PieceId) (H e theta : ℝ)
    (hH : 0 ≤ H) (he : 0 ≤ e) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (x y : ℝ) (swapped : Bool) : State :=
  split state parent H e theta hH he ht₀ ht₁ x y swapped
    (state.freshEndpointAvoiding forbidden) (state.freshEndpointAvoiding forbidden + 1)

theorem splitAvoiding_valid {side : ℝ} {state : State} (hvalid : state.Valid side)
    (forbidden : Finset PieceId) (parent : PieceId) (hparent : parent ∈ state.active)
    (H e theta : ℝ) (hH : 0 ≤ H) (he : 0 ≤ e) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (x y : ℝ) (swapped : Bool)
    (hgeometry : (state.rectangles parent).region =
      AffineBoxes.mapPoint x y swapped '' RowPacking.box 0 0 e H) :
    (splitAvoiding state forbidden parent H e theta hH he ht₀ ht₁ x y swapped).Valid side := by
  apply split_valid hvalid parent hparent H e theta hH he ht₀ ht₁ x y swapped
    _ _ (by omega) hgeometry
  intro tag hmem
  have hactive := Finset.mem_of_mem_erase hmem
  cases tag with
  | false =>
      exact (state.freshEndpointAvoiding_unused forbidden 0).1
        (by simpa only [labels, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using hactive)
  | true => exact (state.freshEndpointAvoiding_unused forbidden 1).1 hactive

end EndpointOperation

end

end TailPacking.PackingState
