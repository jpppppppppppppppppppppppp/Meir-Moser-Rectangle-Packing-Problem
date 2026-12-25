import ProofFormalization.RegistryTransactions

namespace TailPacking.PackingState

open Set
noncomputable section

namespace RowOperation

/-- The natural width and the actual gap height of a newly created principal job. -/
theorem localPrincipal_dimensions (row : PrescribedRow) (j : Fin row.demand)
    (hn : 16 ≤ row.indices j) (heligible : row.indices j ∈ Windows.admissible row.H) :
    (localRectangle row (.inl (j, false))).longSide = 1 / (row.indices j : ℝ) ∧
      (localRectangle row (.inl (j, false))).shortSide = row.H - 1 / ((row.indices j : ℝ) + 1) := by
  have hupper := ((Windows.admissible_iff_profile _ _).mp heligible).2.2
  have hgap := RowPacking.principal_gap_shorter_than_width hn hupper
  have horder : row.H - 1 / ((row.indices j : ℝ) + 1) ≤ 1 / (row.indices j : ℝ) := hgap.le
  simp only [localRectangle, Rectangle.longSide, Rectangle.shortSide, tileWidth, tileHeight,
    Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one, max_eq_left horder, min_eq_right horder, and_self]

theorem start_principal_rectangle (state : State) (parent : PieceId) (row : PrescribedRow)
    (x y : ℝ) (swapped : Bool) (endpointId : ℕ) (j : Fin row.demand) :
    (start state parent row x y swapped endpointId).rectangles (.principal (row.indices j)) =
      (localRectangle row (.inl (j, false))).map x y swapped := by
  exact State.refineFamily_rectangle_at state parent _ _ (labels_injective row endpointId) (.inl (j, false))

theorem startAndSplit_principal_rectangle (state : State) (forbidden : Finset PieceId) (parent : PieceId)
    (row : PrescribedRow) (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (j : Fin row.demand) :
    (startAndSplit state forbidden parent row x y swapped theta ht₀ ht₁).rectangles (.principal (row.indices j)) =
      (localRectangle row (.inl (j, false))).map x y swapped := by
  have hmem : PieceId.principal (row.indices j) ∈
      (startAvoiding state forbidden parent row x y swapped).active :=
    State.refineFamily_new_label state parent (labels row (state.freshEndpointAvoiding forbidden))
      (mappedRectangle row x y swapped) (.inl (j, false))
  rw [startAndSplit, splitPlacedTerminal_old_rectangle _ _ _ _ _ _ _ _ _ _ hmem (by simp)]
  exact start_principal_rectangle state parent row x y swapped _ j

theorem startAndSplit_principal_dimensions (state : State) (forbidden : Finset PieceId) (parent : PieceId)
    (row : PrescribedRow) (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (j : Fin row.demand) (hn : 16 ≤ row.indices j)
    (heligible : row.indices j ∈ Windows.admissible row.H) :
    ((startAndSplit state forbidden parent row x y swapped theta ht₀ ht₁).rectangles (.principal (row.indices j))).longSide =
        1 / (row.indices j : ℝ) ∧
      ((startAndSplit state forbidden parent row x y swapped theta ht₀ ht₁).rectangles (.principal (row.indices j))).shortSide =
        row.H - 1 / ((row.indices j : ℝ) + 1) := by
  rw [startAndSplit_principal_rectangle, Rectangle.longSide_map, Rectangle.shortSide_map]
  exact localPrincipal_dimensions row j hn heligible

theorem startAndSplit_principal_mem_iff (state : State) (forbidden : Finset PieceId) (parent : PieceId)
    (row : PrescribedRow) (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (n : ℕ) :
    PieceId.principal n ∈ (startAndSplit state forbidden parent row x y swapped theta ht₀ ht₁).active ↔
      (PieceId.principal n ∈ state.active ∧ PieceId.principal n ≠ parent) ∨ n ∈ Scheduling.rowMembers row := by
  rw [startAndSplit_job_mem_iff _ _ _ _ _ _ _ _ _ _ _ (by trivial), newJobs, mem_rowNewJobs,
    Scheduling.mem_rowMembers]
  simp only [PieceId.principal.injEq, reduceCtorEq, or_false]
  aesop

end RowOperation

namespace MainRowOperation

theorem start_principal_rectangle (state : State) (row : RowOperation.PrescribedRow)
    (longSide : ℝ) (hfit : row.H ≤ longSide) (x y : ℝ) (swapped : Bool) (endpointId : ℕ)
    (j : Fin row.demand) :
    (start state row longSide hfit x y swapped endpointId).rectangles (.principal (row.indices j)) =
      (RowOperation.localRectangle row (.inl (j, false))).map x y swapped := by
  exact State.refineFamily_rectangle_at state .primary _ _ (labels_injective row endpointId) (.inl (.inl (j, false)))

theorem startAndSplit_principal_rectangle (state : State) (forbidden : Finset PieceId)
    (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (j : Fin row.demand) :
    (startAndSplit state forbidden row longSide hfit x y swapped theta ht₀ ht₁).rectangles (.principal (row.indices j)) =
      (RowOperation.localRectangle row (.inl (j, false))).map x y swapped := by
  have hmem : PieceId.principal (row.indices j) ∈
      (startAvoiding state forbidden row longSide hfit x y swapped).active :=
    State.refineFamily_new_label state .primary (labels row (state.freshEndpointAvoiding forbidden))
      (mappedRectangle row longSide hfit x y swapped) (.inl (.inl (j, false)))
  rw [startAndSplit, splitPlacedTerminal_old_rectangle _ _ _ _ _ _ _ _ _ _ hmem (by simp)]
  exact start_principal_rectangle state row longSide hfit x y swapped _ j

theorem startAndSplit_principal_dimensions (state : State) (forbidden : Finset PieceId)
    (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (j : Fin row.demand) (hn : 16 ≤ row.indices j)
    (heligible : row.indices j ∈ Windows.admissible row.H) :
    ((startAndSplit state forbidden row longSide hfit x y swapped theta ht₀ ht₁).rectangles (.principal (row.indices j))).longSide =
        1 / (row.indices j : ℝ) ∧
      ((startAndSplit state forbidden row longSide hfit x y swapped theta ht₀ ht₁).rectangles (.principal (row.indices j))).shortSide =
        row.H - 1 / ((row.indices j : ℝ) + 1) := by
  rw [startAndSplit_principal_rectangle, Rectangle.longSide_map, Rectangle.shortSide_map]
  exact RowOperation.localPrincipal_dimensions row j hn heligible

theorem startAndSplit_principal_mem_iff (state : State) (forbidden : Finset PieceId)
    (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (n : ℕ) :
    PieceId.principal n ∈ (startAndSplit state forbidden row longSide hfit x y swapped theta ht₀ ht₁).active ↔
      PieceId.principal n ∈ state.active ∨ n ∈ Scheduling.rowMembers row := by
  rw [startAndSplit_job_mem_iff _ _ _ _ _ _ _ _ _ _ _ _ (by trivial), newJobs, mem_rowNewJobs,
    Scheduling.mem_rowMembers]
  simp only [PieceId.principal.injEq, reduceCtorEq, or_false]
  aesop

end MainRowOperation
end
end TailPacking.PackingState
