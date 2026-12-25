import ProofFormalization.RectangleOrientation

/-!
# Exact active-job and old-rectangle interfaces for the protocol registry
-/

namespace TailPacking.PackingState

open Set

noncomputable section

namespace State

theorem refineFamily_active_iff {ι : Type*} [Fintype ι] (state : State)
    (parent : PieceId) (labels : ι → PieceId) (rectangles : ι → Rectangle) (key : PieceId) :
    key ∈ (state.refineFamily parent labels rectangles).active ↔
      (key ∈ state.active ∧ key ≠ parent) ∨ ∃ i, labels i = key := by
  classical
  simp only [refineFamily, refine, Finset.mem_union, Finset.mem_erase, Finset.mem_image,
    Finset.mem_univ, true_and]
  tauto

theorem refineFamily_old_rectangle {ι : Type*} [Fintype ι] (state : State)
    (parent : PieceId) (labels : ι → PieceId) (rectangles : ι → Rectangle)
    (hfresh : ∀ i, labels i ∉ state.active.erase parent)
    {key : PieceId} (hkey : key ∈ state.active) (hne : key ≠ parent) :
    (state.refineFamily parent labels rectangles).rectangles key = state.rectangles key := by
  classical
  have hnot : key ∉ Finset.univ.image labels := by
    rintro hmem
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hmem
    exact hfresh i (Finset.mem_erase.mpr ⟨hne, hkey⟩)
  simp only [refineFamily, refine, if_neg hnot]

end State

namespace RowOperation

theorem start_job_mem_iff (state : State) (parent : PieceId) (row : PrescribedRow)
    (x y : ℝ) (swapped : Bool) (endpointId : ℕ) (key : PieceId) (hjob : key.IsJob) :
    key ∈ (start state parent row x y swapped endpointId).active ↔
      (key ∈ state.active ∧ key ≠ parent) ∨
        (∃ j : Fin row.demand, key = .principal (row.indices j)) ∨ key = .endpoint endpointId := by
  rw [start, State.refineFamily_active_iff]
  apply or_congr_right
  constructor
  · rintro ⟨tag, htag⟩
    cases tag with
    | inl tag =>
        rcases tag with ⟨j, bit⟩
        cases bit with
        | false => exact Or.inl ⟨j, htag.symm⟩
        | true => exact False.elim ((hjob.ne_tile (row.indices j)) htag.symm)
    | inr u => exact Or.inr htag.symm
  · rintro (⟨j, rfl⟩ | rfl)
    · exact ⟨Sum.inl (j, false), rfl⟩
    · exact ⟨Sum.inr (), rfl⟩

end RowOperation

namespace MainRowOperation

theorem start_job_mem_iff (state : State) (row : RowOperation.PrescribedRow)
    (longSide : ℝ) (hfit : row.H ≤ longSide) (x y : ℝ) (swapped : Bool) (endpointId : ℕ)
    (key : PieceId) (hjob : key.IsJob) :
    key ∈ (start state row longSide hfit x y swapped endpointId).active ↔
      key ∈ state.active ∨ (∃ j : Fin row.demand, key = .principal (row.indices j)) ∨ key = .endpoint endpointId := by
  have hne : key ≠ .primary := by cases key <;> simp_all [PieceId.IsJob]
  rw [start, State.refineFamily_active_iff]
  apply or_congr (and_iff_left hne)
  constructor
  · rintro ⟨tag, htag⟩
    cases tag with
    | inl tag =>
        cases tag with
        | inl tag =>
            rcases tag with ⟨j, bit⟩
            cases bit with
            | false => exact Or.inl ⟨j, htag.symm⟩
            | true => exact False.elim ((hjob.ne_tile (row.indices j)) htag.symm)
        | inr u => exact Or.inr htag.symm
    | inr u => exact False.elim (hne htag.symm)
  · rintro (⟨j, rfl⟩ | rfl)
    · exact ⟨Sum.inl (Sum.inl (j, false)), rfl⟩
    · exact ⟨Sum.inl (Sum.inr ()), rfl⟩

end MainRowOperation

namespace EndpointOperation

theorem split_active_iff (state : State) (parent : PieceId) (H e theta : ℝ)
    (hH : 0 ≤ H) (he : 0 ≤ e) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (x y : ℝ) (swapped : Bool) (leftId rightId : ℕ) (key : PieceId) :
    key ∈ (split state parent H e theta hH he ht₀ ht₁ x y swapped leftId rightId).active ↔
      (key ∈ state.active ∧ key ≠ parent) ∨ key = .endpoint leftId ∨ key = .endpoint rightId := by
  rw [split, State.refineFamily_active_iff]
  apply or_congr_right
  constructor
  · rintro ⟨tag, htag⟩
    cases tag with
    | false => exact Or.inl htag.symm
    | true => exact Or.inr htag.symm
  · rintro (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

end EndpointOperation

def terminalChildBase (state : State) (forbidden : Finset PieceId) (terminalId : ℕ) : ℕ :=
  state.freshEndpointAvoiding (insert (.endpoint terminalId) forbidden)

def rowNewJobs (row : RowOperation.PrescribedRow) (childBase : ℕ) : Finset PieceId :=
  ((Finset.range row.demand).image (fun j => PieceId.principal (row.indices j))) ∪
    {.endpoint childBase, .endpoint (childBase + 1)}

theorem mem_rowNewJobs (row : RowOperation.PrescribedRow) (childBase : ℕ) (key : PieceId) :
    key ∈ rowNewJobs row childBase ↔
      (∃ j : Fin row.demand, key = .principal (row.indices j)) ∨
        key = .endpoint childBase ∨ key = .endpoint (childBase + 1) := by
  classical
  simp only [rowNewJobs, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
    Finset.mem_singleton]
  apply or_congr_left
  constructor
  · rintro ⟨j, hj, hkey⟩
    exact ⟨⟨j, hj⟩, hkey.symm⟩
  · rintro ⟨j, hkey⟩
    exact ⟨j, j.isLt, hkey.symm⟩

theorem splitPlacedTerminal_active_iff (state : State) (forbidden : Finset PieceId) (terminalId : ℕ)
    (row : RowOperation.PrescribedRow) (x y : ℝ) (swapped : Bool)
    (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) (key : PieceId) :
    key ∈ (splitPlacedTerminal state forbidden terminalId row x y swapped theta ht₀ ht₁).active ↔
      (key ∈ state.active ∧ key ≠ .endpoint terminalId) ∨
        key = .endpoint (terminalChildBase state forbidden terminalId) ∨
        key = .endpoint (terminalChildBase state forbidden terminalId + 1) :=
  EndpointOperation.split_active_iff state _ _ _ _ _ _ _ _ _ _ _ _ _ key

namespace RowOperation

def newJobs (state : State) (forbidden : Finset PieceId) (parent : PieceId) (row : PrescribedRow)
    (x y : ℝ) (swapped : Bool) : Finset PieceId :=
  rowNewJobs row (terminalChildBase (startAvoiding state forbidden parent row x y swapped)
    forbidden (state.freshEndpointAvoiding forbidden))

theorem startAndSplit_job_mem_iff (state : State) (forbidden : Finset PieceId) (parent : PieceId)
    (row : PrescribedRow) (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (key : PieceId) (hjob : key.IsJob) :
    key ∈ (startAndSplit state forbidden parent row x y swapped theta ht₀ ht₁).active ↔
      (key ∈ state.active ∧ key ≠ parent) ∨ key ∈ newJobs state forbidden parent row x y swapped := by
  have hterminal : PieceId.endpoint (state.freshEndpointAvoiding forbidden) ∉ state.active := by
    simpa only [Nat.add_zero] using (state.freshEndpointAvoiding_unused forbidden 0).1
  have hold : key ∈ state.active → key ≠ .endpoint (state.freshEndpointAvoiding forbidden) := by
    intro hkey heq
    exact hterminal (heq ▸ hkey)
  have hprincipal : (∃ j : Fin row.demand, key = .principal (row.indices j)) →
      key ≠ .endpoint (state.freshEndpointAvoiding forbidden) := by
    rintro ⟨j, rfl⟩
    simp
  rw [startAndSplit, splitPlacedTerminal_active_iff, startAvoiding, start_job_mem_iff _ _ _ _ _ _ _ key hjob]
  rw [newJobs, mem_rowNewJobs]
  tauto

theorem startAndSplit_old_rectangle {state : State} (htracked : state.SourceTracked)
    (forbidden : Finset PieceId) (parent : PieceId) (row : PrescribedRow)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (hunused : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ state.active)
    {key : PieceId} (hkey : key ∈ state.active) (hne : key ≠ parent) :
    (startAndSplit state forbidden parent row x y swapped theta ht₀ ht₁).rectangles key = state.rectangles key := by
  let intermediate := startAvoiding state forbidden parent row x y swapped
  let terminalId := state.freshEndpointAvoiding forbidden
  have hterminal : PieceId.endpoint terminalId ∉ state.active := by
    simpa only [Nat.add_zero] using (state.freshEndpointAvoiding_unused forbidden 0).1
  have hnotTerminal : key ≠ .endpoint terminalId := fun heq => hterminal (heq ▸ hkey)
  have hrowFresh := fresh_labels_of_endpoint_unused htracked parent row terminalId hterminal hunused
  have hrowEq : intermediate.rectangles key = state.rectangles key :=
    State.refineFamily_old_rectangle state parent _ _ hrowFresh hkey hne
  have hmem : key ∈ intermediate.active := by
    dsimp [intermediate, startAvoiding]
    rw [start, State.refineFamily_active_iff]
    exact Or.inl ⟨hkey, hne⟩
  have hsplitFresh : ∀ tag : Bool,
      EndpointOperation.labels (terminalChildBase intermediate forbidden terminalId)
        (terminalChildBase intermediate forbidden terminalId + 1) tag ∉ intermediate.active.erase (.endpoint terminalId) := by
    intro tag htag
    have hactive := Finset.mem_of_mem_erase htag
    cases tag with
    | false =>
        exact (intermediate.freshEndpointAvoiding_unused (insert (.endpoint terminalId) forbidden) 0).1
          (by simpa only [EndpointOperation.labels, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using hactive)
    | true =>
        apply (intermediate.freshEndpointAvoiding_unused (insert (PieceId.endpoint terminalId) forbidden) 1).1
        simpa only [EndpointOperation.labels, ↓reduceIte] using hactive
  exact (State.refineFamily_old_rectangle intermediate (.endpoint terminalId) _ _ hsplitFresh hmem hnotTerminal).trans hrowEq

end RowOperation

namespace MainRowOperation

def newJobs (state : State) (forbidden : Finset PieceId) (row : RowOperation.PrescribedRow)
    (longSide : ℝ) (hfit : row.H ≤ longSide) (x y : ℝ) (swapped : Bool) : Finset PieceId :=
  rowNewJobs row (terminalChildBase (startAvoiding state forbidden row longSide hfit x y swapped)
    forbidden (state.freshEndpointAvoiding forbidden))

theorem startAndSplit_job_mem_iff (state : State) (forbidden : Finset PieceId)
    (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (key : PieceId) (hjob : key.IsJob) :
    key ∈ (startAndSplit state forbidden row longSide hfit x y swapped theta ht₀ ht₁).active ↔
      key ∈ state.active ∨ key ∈ newJobs state forbidden row longSide hfit x y swapped := by
  have hterminal : PieceId.endpoint (state.freshEndpointAvoiding forbidden) ∉ state.active := by
    simpa only [Nat.add_zero] using (state.freshEndpointAvoiding_unused forbidden 0).1
  have hold : key ∈ state.active → key ≠ .endpoint (state.freshEndpointAvoiding forbidden) := by
    intro hkey heq
    exact hterminal (heq ▸ hkey)
  have hprincipal : (∃ j : Fin row.demand, key = .principal (row.indices j)) →
      key ≠ .endpoint (state.freshEndpointAvoiding forbidden) := by
    rintro ⟨j, rfl⟩
    simp
  rw [startAndSplit, splitPlacedTerminal_active_iff, startAvoiding, start_job_mem_iff _ _ _ _ _ _ _ _ key hjob]
  rw [newJobs, mem_rowNewJobs]
  tauto

end MainRowOperation


theorem rowNewJobs_are_jobs (row : RowOperation.PrescribedRow) (childBase : ℕ) {key : PieceId}
    (hkey : key ∈ rowNewJobs row childBase) : key.IsJob := by
  rw [mem_rowNewJobs] at hkey
  rcases hkey with ⟨j, rfl⟩ | rfl | rfl <;> trivial

theorem splitPlacedTerminal_old_rectangle (state : State) (forbidden : Finset PieceId) (terminalId : ℕ)
    (row : RowOperation.PrescribedRow) (x y : ℝ) (swapped : Bool)
    (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    {key : PieceId} (hkey : key ∈ state.active) (hne : key ≠ .endpoint terminalId) :
    (splitPlacedTerminal state forbidden terminalId row x y swapped theta ht₀ ht₁).rectangles key = state.rectangles key := by
  have hsplitFresh : ∀ tag : Bool,
      EndpointOperation.labels (terminalChildBase state forbidden terminalId)
        (terminalChildBase state forbidden terminalId + 1) tag ∉ state.active.erase (.endpoint terminalId) := by
    intro tag htag
    have hactive := Finset.mem_of_mem_erase htag
    cases tag with
    | false =>
        exact (state.freshEndpointAvoiding_unused (insert (.endpoint terminalId) forbidden) 0).1
          (by simpa only [EndpointOperation.labels, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using hactive)
    | true =>
        apply (state.freshEndpointAvoiding_unused (insert (PieceId.endpoint terminalId) forbidden) 1).1
        simpa only [EndpointOperation.labels, ↓reduceIte] using hactive
  exact State.refineFamily_old_rectangle state (.endpoint terminalId) _ _ hsplitFresh hkey hne

namespace MainRowOperation

theorem startAndSplit_old_rectangle {state : State} (htracked : state.SourceTracked)
    (forbidden : Finset PieceId) (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (hunused : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ state.active)
    {key : PieceId} (hkey : key ∈ state.active) (hne : key ≠ .primary) :
    (startAndSplit state forbidden row longSide hfit x y swapped theta ht₀ ht₁).rectangles key = state.rectangles key := by
  let intermediate := startAvoiding state forbidden row longSide hfit x y swapped
  let terminalId := state.freshEndpointAvoiding forbidden
  have hterminal : PieceId.endpoint terminalId ∉ state.active := by
    simpa only [Nat.add_zero] using (state.freshEndpointAvoiding_unused forbidden 0).1
  have hnotTerminal : key ≠ .endpoint terminalId := fun heq => hterminal (heq ▸ hkey)
  have hrowFresh := RowOperation.fresh_labels_of_endpoint_unused htracked .primary row terminalId hterminal hunused
  have hallFresh : ∀ tag : Tags row, labels row terminalId tag ∉ state.active.erase .primary := by
    intro tag
    cases tag with
    | inl tag => exact hrowFresh tag
    | inr u => simp [labels]
  have hrowEq : intermediate.rectangles key = state.rectangles key :=
    State.refineFamily_old_rectangle state .primary _ _ hallFresh hkey hne
  have hmem : key ∈ intermediate.active := by
    dsimp [intermediate, startAvoiding]
    rw [start, State.refineFamily_active_iff]
    exact Or.inl ⟨hkey, hne⟩
  exact (splitPlacedTerminal_old_rectangle intermediate forbidden terminalId row x y swapped theta ht₀ ht₁ hmem hnotTerminal).trans hrowEq

end MainRowOperation

end

end TailPacking.PackingState
