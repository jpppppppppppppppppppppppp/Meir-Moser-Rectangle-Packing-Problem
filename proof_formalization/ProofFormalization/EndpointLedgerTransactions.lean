import ProofFormalization.EndpointExecution
import ProofFormalization.PrincipalLedgerTransactions
import ProofFormalization.EndpointLoads

/-! The two actual endpoint children give the exact new reservation load. -/
namespace TailPacking.Scheduling.Registry

open Set PackingState
noncomputable section
set_option maxHeartbeats 800000
attribute [local instance] Classical.propDecidable

theorem registerGeometry_endpointLoad (registry : Registry) (after : State) (created N : ℕ) :
    (registry.registerGeometry after created).endpointLoad N = registry.endpointLoad N +
      ∑ key ∈ registry.newGeometryKeys after, match key with
        | .endpoint _ => Jobs.fractionalLoad N (after.rectangles key).longSide (after.rectangles key).shortSide
        | _ => 0 := by
  change (∑ key ∈ registry.registered ∪ registry.newGeometryKeys after,
      match key with
      | .endpoint _ => Jobs.fractionalLoad N ((registry.registerGeometry after created).records key).width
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
      | .endpoint _ => Jobs.fractionalLoad N ((registry.extend _ _).records key).width ((registry.extend _ _).records key).height
      | _ => 0) = _
    rw [hr]
    cases key <;> rfl


theorem registerGeometry_endpointLoad_of_children (registry : Registry) (after : State)
    (created N base : ℕ) (H e theta : ℝ)
    (hkeys : ∀ n, PieceId.endpoint n ∈ registry.newGeometryKeys after ↔ n = base ∨ n = base + 1)
    (hleft : ((after.rectangles (.endpoint base)).longSide, (after.rectangles (.endpoint base)).shortSide) =
      (H, theta * e))
    (hright : ((after.rectangles (.endpoint (base + 1))).longSide,
      (after.rectangles (.endpoint (base + 1))).shortSide) = (H, (1 - theta) * e)) :
    (registry.registerGeometry after created).endpointLoad N =
      registry.endpointLoad N + Endpoints.endpointLoad N H e theta := by
  rw [registerGeometry_endpointLoad]
  congr 1
  let contribution : PieceId → ℝ := fun key => match key with
    | .endpoint _ => Jobs.fractionalLoad N (after.rectangles key).longSide (after.rectangles key).shortSide
    | _ => 0
  have hsub : ({PieceId.endpoint base, PieceId.endpoint (base + 1)} : Finset PieceId) ⊆
      registry.newGeometryKeys after := by
    intro key hkey
    rcases Finset.mem_insert.mp hkey with rfl | hkey
    · exact (hkeys base).mpr (Or.inl rfl)
    · have heq := Finset.mem_singleton.mp hkey
      subst key
      exact (hkeys (base + 1)).mpr (Or.inr rfl)
  have hsum : (∑ key ∈ ({PieceId.endpoint base, PieceId.endpoint (base + 1)} : Finset PieceId), contribution key) =
      ∑ key ∈ registry.newGeometryKeys after, contribution key := by
    apply Finset.sum_subset hsub
    intro key hkey hnot
    cases key with
    | primary => rfl
    | tile n => rfl
    | principal n => rfl
    | endpoint n =>
      have hn := (hkeys n).mp hkey
      exact False.elim (hnot (by simp only [Finset.mem_insert, Finset.mem_singleton]; rcases hn with rfl | rfl <;> simp))
  change (∑ key ∈ registry.newGeometryKeys after, contribution key) = _
  rw [← hsum]
  simp only [Finset.sum_insert (by simp : PieceId.endpoint base ∉ ({PieceId.endpoint (base + 1)} : Finset PieceId)),
    Finset.sum_singleton, contribution, Endpoints.endpointLoad]
  simp only [Prod.mk.injEq] at hleft hright
  rw [hleft.1, hleft.2, hright.1, hright.2]


theorem inherited_transaction_endpointLoad {registry : Registry} {before : State}
    (hwaiting : registry.WaitingCorrespondence before) (parent : PieceId)
    (row : RowOperation.PrescribedRow) (x y : ℝ) (swapped : Bool)
    (theta : ℝ) (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ))
    (hendpoint : row.endpoint ≤ (1 + Geometry.eta) * row.H) (created N : ℕ) :
    ((registry.activate parent).registerGeometry
      (RowOperation.startAndSplit before registry.registered parent row x y swapped theta
        (by linarith) (by linarith)) created).endpointLoad N =
      registry.endpointLoad N + Endpoints.endpointLoad N row.H row.endpoint theta := by
  let after := RowOperation.startAndSplit before registry.registered parent row x y swapped theta
    (by linarith) (by linarith)
  let base := RowOperation.childBase before registry.registered parent row x y swapped
  have hkeys : ∀ n, PieceId.endpoint n ∈ (registry.activate parent).newGeometryKeys after ↔
      n = base ∨ n = base + 1 := by
    intro n
    rw [mem_newGeometryKeys]
    constructor
    · intro hn
      have hactive := (RowOperation.startAndSplit_endpoint_mem_iff before registry.registered parent row
        x y swapped theta (by linarith) (by linarith) n).mp hn.1
      exact hactive.resolve_left (fun hold => hn.2.2 ((hwaiting (.endpoint n) (by trivial)).1.mp hold.1).1)
    · intro hn
      refine ⟨(RowOperation.startAndSplit_endpoint_mem_iff before registry.registered parent row
        x y swapped theta (by linarith) (by linarith) n).mpr (Or.inr hn), trivial, ?_⟩
      rcases hn with rfl | rfl
      · simpa only [Nat.add_zero] using
          (RowOperation.childBase_unused before registry.registered parent row x y swapped 0).2
      · exact (RowOperation.childBase_unused before registry.registered parent row x y swapped 1).2
  have hshape := RowOperation.startAndSplit_children_dimensions before registry.registered parent row
    x y swapped theta htLower htUpper hendpoint
  have h := registerGeometry_endpointLoad_of_children (registry.activate parent) after created N base
    row.H row.endpoint theta hkeys hshape.1 hshape.2
  rw [(activation_preserves_loads registry parent N).2] at h
  exact h

theorem main_transaction_endpointLoad {registry : Registry} {before : State}
    (hwaiting : registry.WaitingCorrespondence before) (row : RowOperation.PrescribedRow)
    (longSide : ℝ) (hfit : row.H ≤ longSide) (x y : ℝ) (swapped : Bool)
    (theta : ℝ) (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ))
    (hendpoint : row.endpoint ≤ (1 + Geometry.eta) * row.H) (created N : ℕ) :
    (registry.registerGeometry
      (MainRowOperation.startAndSplit before registry.registered row longSide hfit x y swapped theta
        (by linarith) (by linarith)) created).endpointLoad N =
      registry.endpointLoad N + Endpoints.endpointLoad N row.H row.endpoint theta := by
  let after := MainRowOperation.startAndSplit before registry.registered row longSide hfit x y swapped theta
    (by linarith) (by linarith)
  let base := MainRowOperation.childBase before registry.registered row longSide hfit x y swapped
  have hkeys : ∀ n, PieceId.endpoint n ∈ registry.newGeometryKeys after ↔ n = base ∨ n = base + 1 := by
    intro n
    rw [mem_newGeometryKeys]
    constructor
    · intro hn
      have hactive := (MainRowOperation.startAndSplit_endpoint_mem_iff before registry.registered row
        longSide hfit x y swapped theta (by linarith) (by linarith) n).mp hn.1
      exact hactive.resolve_left (fun hold => hn.2.2 ((hwaiting (.endpoint n) (by trivial)).1.mp hold).1)
    · intro hn
      refine ⟨(MainRowOperation.startAndSplit_endpoint_mem_iff before registry.registered row
        longSide hfit x y swapped theta (by linarith) (by linarith) n).mpr (Or.inr hn), trivial, ?_⟩
      rcases hn with rfl | rfl
      · simpa only [Nat.add_zero] using
          (MainRowOperation.childBase_unused before registry.registered row longSide hfit x y swapped 0).2
      · exact (MainRowOperation.childBase_unused before registry.registered row longSide hfit x y swapped 1).2
  have hshape := MainRowOperation.startAndSplit_children_dimensions before registry.registered row longSide hfit
    x y swapped theta htLower htUpper hendpoint
  exact registerGeometry_endpointLoad_of_children registry after created N base
    row.H row.endpoint theta hkeys hshape.1 hshape.2

theorem endpointLoad_eq_of_persists {before after : Registry}
    (hpersist : before.Persists after) (hregistered : after.registered = before.registered) (N : ℕ) :
    after.endpointLoad N = before.endpointLoad N := by
  unfold endpointLoad
  rw [hregistered]
  apply Finset.sum_congr rfl
  intro key hkey
  cases key with
  | primary => rfl
  | tile n => rfl
  | principal n => rfl
  | endpoint n => exact hpersist.fractionalLoad_eq N (.endpoint n) hkey


end
end TailPacking.Scheduling.Registry
