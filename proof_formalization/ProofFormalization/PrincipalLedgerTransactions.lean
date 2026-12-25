import ProofFormalization.PrincipalRowShapes
import ProofFormalization.RegistryPersistence

namespace TailPacking.Scheduling.Registry

open Set PackingState
noncomputable section
set_option maxHeartbeats 800000
attribute [local instance] Classical.propDecidable

/-- Exact finite-sum change of the persistent principal ledger when fresh records are registered. -/
theorem registerGeometry_principalLoad (registry : Registry) (after : State) (created N : ℕ) :
    (registry.registerGeometry after created).principalLoad N = registry.principalLoad N +
      ∑ key ∈ registry.newGeometryKeys after, match key with
        | .principal _ => Jobs.fractionalLoad N (after.rectangles key).longSide (after.rectangles key).shortSide
        | _ => 0 := by
  change (∑ key ∈ registry.registered ∪ registry.newGeometryKeys after,
      match key with
      | .principal _ => Jobs.fractionalLoad N ((registry.registerGeometry after created).records key).width
          ((registry.registerGeometry after created).records key).height
      | _ => 0) = _
  rw [Finset.sum_union (newGeometryKeys_fresh registry after)]
  congr 1
  · apply Finset.sum_congr rfl
    intro key hkey
    rw [registerGeometry_old_record registry after created key hkey]
    rfl
  · apply Finset.sum_congr rfl
    intro key hkey
    have hr := extend_new_record registry (registry.newGeometryKeys after)
      (fun key => JobRecord.fresh (after.rectangles key) created) hkey
    change (match key with
      | .principal _ => Jobs.fractionalLoad N ((registry.extend _ _).records key).width ((registry.extend _ _).records key).height
      | _ => 0) = _
    rw [hr]
    cases key <;> rfl

/-- Old waiting principal jobs were already registered; a fresh row contributes
exactly its own principal identifiers, irrespective of endpoint identifiers. -/
theorem newGeometryKeys_principal_iff {registry : Registry} {before after : State}
    (row : RowOperation.PrescribedRow)
    (hsource : registry.SourceTracked before)
    (hold : ∀ n, PieceId.principal n ∈ before.active → PieceId.principal n ∈ registry.registered)
    (hunused : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ before.active)
    (hafter : ∀ n, PieceId.principal n ∈ after.active →
      PieceId.principal n ∈ before.active ∨ n ∈ rowMembers row)
    (hnew : ∀ n ∈ rowMembers row, PieceId.principal n ∈ after.active) (n : ℕ) :
    PieceId.principal n ∈ registry.newGeometryKeys after ↔ n ∈ rowMembers row := by
  rw [mem_newGeometryKeys]
  constructor
  · intro h
    exact (hafter n h.1).resolve_left (fun ho => h.2.2 (hold n ho))
  · intro hn
    refine ⟨hnew n hn, trivial, ?_⟩
    obtain ⟨j, rfl⟩ := (mem_rowMembers row n).mp hn
    exact sourceTracked_principal_fresh hsource (hunused j j.isLt)

/-- Translating the new-key sum requires actual key membership and actual rectangle dimensions,
not an assumed total load identity. The concrete row theorems below discharge both. -/
theorem registerGeometry_principalLoad_of_row (registry : Registry) (after : State) (created N : ℕ)
    (members : Finset ℕ) (H : ℝ)
    (hkeys : ∀ n, PieceId.principal n ∈ registry.newGeometryKeys after ↔ n ∈ members)
    (hshape : ∀ n ∈ members, (after.rectangles (.principal n)).longSide = 1 / (n : ℝ) ∧
      (after.rectangles (.principal n)).shortSide = H - 1 / ((n : ℝ) + 1)) :
    (registry.registerGeometry after created).principalLoad N = registry.principalLoad N +
      ∑ n ∈ members, Jobs.fractionalLoad N (1 / (n : ℝ)) (H - 1 / ((n : ℝ) + 1)) := by
  rw [registerGeometry_principalLoad]
  congr 1
  let contribution : PieceId → ℝ := fun key => match key with
    | .principal _ => Jobs.fractionalLoad N (after.rectangles key).longSide (after.rectangles key).shortSide
    | _ => 0
  have hsub : members.image PieceId.principal ⊆ registry.newGeometryKeys after := by
    rintro key hkey
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hkey
    exact (hkeys n).mpr hn
  have hsum : (∑ key ∈ members.image PieceId.principal, contribution key) =
      ∑ key ∈ registry.newGeometryKeys after, contribution key := by
    apply Finset.sum_subset hsub
    intro key hkey hnot
    cases key with
    | primary => rfl
    | tile n => rfl
    | endpoint n => rfl
    | principal n =>
      exact False.elim (hnot (Finset.mem_image.mpr ⟨n, (hkeys n).mp hkey, rfl⟩))
  change (∑ key ∈ registry.newGeometryKeys after, contribution key) = _
  rw [← hsum, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro n hn
    change Jobs.fractionalLoad N (after.rectangles (.principal n)).longSide
      (after.rectangles (.principal n)).shortSide = _
    rw [(hshape n hn).1, (hshape n hn).2]
  · intro a _ b _ heq
    exact PieceId.principal.inj heq

/-- Exact load created by an inherited row, with activation retaining all old reservations. -/
theorem inherited_transaction_principalLoad {registry : Registry} {before : State}
    (hwaiting : registry.WaitingCorrespondence before) (hsource : registry.SourceTracked before)
    (parent : PieceId) (row : RowOperation.PrescribedRow)
    (hunused : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ before.active)
    (hindices : ∀ j < row.demand, 16 ≤ row.indices j)
    (heligible : ∀ j < row.demand, row.indices j ∈ Windows.admissible row.H)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) (created N : ℕ) :
    ((registry.activate parent).registerGeometry
      (RowOperation.startAndSplit before registry.registered parent row x y swapped theta ht₀ ht₁) created).principalLoad N =
      registry.principalLoad N + ∑ n ∈ rowMembers row,
        Jobs.fractionalLoad N (1 / (n : ℝ)) (row.H - 1 / ((n : ℝ) + 1)) := by
  let after := RowOperation.startAndSplit before registry.registered parent row x y swapped theta ht₀ ht₁
  have hkeys : ∀ n, PieceId.principal n ∈ (registry.activate parent).newGeometryKeys after ↔ n ∈ rowMembers row := by
    apply newGeometryKeys_principal_iff row hsource
      (fun n hn => ((hwaiting (.principal n) (by trivial)).1.mp hn).1) hunused
    · intro n hn
      rcases (RowOperation.startAndSplit_principal_mem_iff _ _ _ _ _ _ _ _ _ _ _).mp hn with hold | hnew
      · exact Or.inl hold.1
      · exact Or.inr hnew
    · intro n hn
      exact (RowOperation.startAndSplit_principal_mem_iff _ _ _ _ _ _ _ _ _ _ _).mpr (Or.inr hn)
  have hshape : ∀ n ∈ rowMembers row, (after.rectangles (.principal n)).longSide = 1 / (n : ℝ) ∧
      (after.rectangles (.principal n)).shortSide = row.H - 1 / ((n : ℝ) + 1) := by
    intro n hn
    obtain ⟨j, rfl⟩ := (mem_rowMembers row n).mp hn
    exact RowOperation.startAndSplit_principal_dimensions before registry.registered parent row
      x y swapped theta ht₀ ht₁ j (hindices j j.isLt) (heligible j j.isLt)
  have h := registerGeometry_principalLoad_of_row (registry.activate parent) after created N
    (rowMembers row) row.H hkeys hshape
  rw [(activation_preserves_loads registry parent N).1] at h
  exact h

/-- Exact load created by the actual main-row-and-immediate-endpoint-split transaction. -/
theorem main_transaction_principalLoad {registry : Registry} {before : State}
    (hwaiting : registry.WaitingCorrespondence before) (hsource : registry.SourceTracked before)
    (row : RowOperation.PrescribedRow)
    (hunused : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ before.active)
    (hindices : ∀ j < row.demand, 16 ≤ row.indices j)
    (heligible : ∀ j < row.demand, row.indices j ∈ Windows.admissible row.H)
    (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) (created N : ℕ) :
    (registry.registerGeometry
      (MainRowOperation.startAndSplit before registry.registered row longSide hfit x y swapped theta ht₀ ht₁) created).principalLoad N =
      registry.principalLoad N + ∑ n ∈ rowMembers row,
        Jobs.fractionalLoad N (1 / (n : ℝ)) (row.H - 1 / ((n : ℝ) + 1)) := by
  let after := MainRowOperation.startAndSplit before registry.registered row longSide hfit x y swapped theta ht₀ ht₁
  have hkeys : ∀ n, PieceId.principal n ∈ registry.newGeometryKeys after ↔ n ∈ rowMembers row := by
    apply newGeometryKeys_principal_iff row hsource
      (fun n hn => ((hwaiting (.principal n) (by trivial)).1.mp hn).1) hunused
    · intro n hn
      exact (MainRowOperation.startAndSplit_principal_mem_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hn
    · intro n hn
      exact (MainRowOperation.startAndSplit_principal_mem_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr (Or.inr hn)
  apply registerGeometry_principalLoad_of_row registry after created N (rowMembers row) row.H hkeys
  intro n hn
  obtain ⟨j, rfl⟩ := (mem_rowMembers row n).mp hn
  exact MainRowOperation.startAndSplit_principal_dimensions before registry.registered row longSide hfit
    x y swapped theta ht₀ ht₁ j (hindices j j.isLt) (heligible j j.isLt)

/-- The principal identifiers of the extended persistent registry are exactly the
old identifiers together with the row's source indices. -/
theorem registerGeometry_principal_registered_iff (registry : Registry) (after : State) (created : ℕ)
    (members : Finset ℕ)
    (hkeys : ∀ n, PieceId.principal n ∈ registry.newGeometryKeys after ↔ n ∈ members) (n : ℕ) :
    PieceId.principal n ∈ (registry.registerGeometry after created).registered ↔
      PieceId.principal n ∈ registry.registered ∨ n ∈ members := by
  change PieceId.principal n ∈ registry.registered ∪ registry.newGeometryKeys after ↔ _
  rw [Finset.mem_union, hkeys]

theorem inherited_transaction_registered_principal {registry : Registry} {before : State}
    (hwaiting : registry.WaitingCorrespondence before) (hsource : registry.SourceTracked before)
    (parent : PieceId) (row : RowOperation.PrescribedRow)
    (hunused : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ before.active)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) (created n : ℕ) :
    PieceId.principal n ∈ ((registry.activate parent).registerGeometry
      (RowOperation.startAndSplit before registry.registered parent row x y swapped theta ht₀ ht₁) created).registered ↔
      PieceId.principal n ∈ registry.registered ∨ n ∈ rowMembers row := by
  apply registerGeometry_principal_registered_iff
  apply newGeometryKeys_principal_iff row hsource
    (fun n hn => ((hwaiting (.principal n) (by trivial)).1.mp hn).1) hunused
  · intro n hn
    exact ((RowOperation.startAndSplit_principal_mem_iff _ _ _ _ _ _ _ _ _ _ _).mp hn).imp And.left id
  · intro n hn
    exact (RowOperation.startAndSplit_principal_mem_iff _ _ _ _ _ _ _ _ _ _ _).mpr (Or.inr hn)

theorem main_transaction_registered_principal {registry : Registry} {before : State}
    (hwaiting : registry.WaitingCorrespondence before) (hsource : registry.SourceTracked before)
    (row : RowOperation.PrescribedRow)
    (hunused : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ before.active)
    (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) (created n : ℕ) :
    PieceId.principal n ∈ (registry.registerGeometry
      (MainRowOperation.startAndSplit before registry.registered row longSide hfit x y swapped theta ht₀ ht₁) created).registered ↔
      PieceId.principal n ∈ registry.registered ∨ n ∈ rowMembers row := by
  apply registerGeometry_principal_registered_iff
  apply newGeometryKeys_principal_iff row hsource
    (fun n hn => ((hwaiting (.principal n) (by trivial)).1.mp hn).1) hunused
  · intro n hn
    exact (MainRowOperation.startAndSplit_principal_mem_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hn
  · intro n hn
    exact (MainRowOperation.startAndSplit_principal_mem_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr (Or.inr hn)

/-- Deterministic bookkeeping preserves the exact ledger when the set of records
is unchanged and their actual width/height metadata persists. -/
theorem principalLoad_eq_of_persists {before after : Registry}
    (hpersist : before.Persists after) (hregistered : after.registered = before.registered) (N : ℕ) :
    after.principalLoad N = before.principalLoad N := by
  unfold principalLoad
  rw [hregistered]
  apply Finset.sum_congr rfl
  intro key hkey
  cases key with
  | primary => rfl
  | tile n => rfl
  | endpoint n => rfl
  | principal n => exact hpersist.fractionalLoad_eq N (.principal n) hkey

end
end TailPacking.Scheduling.Registry
