import ProofFormalization.RegistryGeometry
import ProofFormalization.RowTransactionInterfaces

/-!
# Persistent registration after actual row-and-split transactions

Freshness is checked against the complete registry, including records of
parents filled earlier. Principal identifiers are protected by their actual
source tiles, and endpoint identifiers by the persistent forbidden set.
-/

namespace TailPacking.Scheduling.Registry

open Set PackingState

noncomputable section

theorem rowNewJobs_fresh {registry : Registry} {before : State}
    (hsource : registry.SourceTracked before) (row : RowOperation.PrescribedRow)
    (hunused : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ before.active)
    (intermediate : State) (terminalId : ℕ) :
    Disjoint registry.registered
      (rowNewJobs row (terminalChildBase intermediate registry.registered terminalId)) := by
  apply Finset.disjoint_left.mpr
  intro key hregistered hnew
  rw [mem_rowNewJobs] at hnew
  rcases hnew with ⟨j, rfl⟩ | rfl | rfl
  · exact hunused j j.isLt (hsource _ hregistered)
  · have h := (intermediate.freshEndpointAvoiding_unused
      (insert (.endpoint terminalId) registry.registered) 0).2
    apply h
    simpa only [Nat.add_zero] using Finset.mem_insert_of_mem hregistered
  · have hmem : PieceId.endpoint
        (intermediate.freshEndpointAvoiding (insert (.endpoint terminalId) registry.registered) + 1) ∈
          insert (.endpoint terminalId) registry.registered := by
      exact Finset.mem_insert.mpr (Or.inr hregistered)
    exact (intermediate.freshEndpointAvoiding_unused
      (insert (.endpoint terminalId) registry.registered) 1).2 hmem

theorem inherited_transaction_waitingCorrespondence {registry : Registry} {before : State}
    (hcorrespondence : registry.WaitingCorrespondence before)
    (hregistrySource : registry.SourceTracked before) (hstateSource : before.SourceTracked)
    (parent : PieceId) (row : RowOperation.PrescribedRow)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (hunused : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ before.active) (created : ℕ) :
    ((registry.activate parent).registerGeometry
      (RowOperation.startAndSplit before registry.registered parent row x y swapped theta ht₀ ht₁) created).WaitingCorrespondence
      (RowOperation.startAndSplit before registry.registered parent row x y swapped theta ht₀ ht₁) := by
  have hfresh : Disjoint registry.registered (RowOperation.newJobs before registry.registered parent row x y swapped) :=
    rowNewJobs_fresh hregistrySource row hunused _ _
  have hnotnew : ∀ key ∈ registry.registered,
      key ∉ RowOperation.newJobs before registry.registered parent row x y swapped := Finset.disjoint_left.mp hfresh
  apply activate_registerGeometry_waitingCorrespondence hcorrespondence parent created
  · intro key hjob hregistered
    rw [RowOperation.startAndSplit_job_mem_iff _ _ _ _ _ _ _ _ _ _ key hjob]
    exact or_iff_left (hnotnew key hregistered)
  · intro key hjob hregistered hafter
    rw [RowOperation.startAndSplit_job_mem_iff _ _ _ _ _ _ _ _ _ _ key hjob] at hafter
    have hold := hafter.resolve_right (hnotnew key hregistered)
    exact RowOperation.startAndSplit_old_rectangle hstateSource _ _ _ _ _ _ _ _ _ hunused hold.1 hold.2

theorem main_transaction_waitingCorrespondence {registry : Registry} {before : State}
    (hcorrespondence : registry.WaitingCorrespondence before)
    (hregistrySource : registry.SourceTracked before) (hstateSource : before.SourceTracked)
    (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (hunused : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ before.active) (created : ℕ) :
    (registry.registerGeometry
      (MainRowOperation.startAndSplit before registry.registered row longSide hfit x y swapped theta ht₀ ht₁) created).WaitingCorrespondence
      (MainRowOperation.startAndSplit before registry.registered row longSide hfit x y swapped theta ht₀ ht₁) := by
  have hfresh : Disjoint registry.registered
      (MainRowOperation.newJobs before registry.registered row longSide hfit x y swapped) :=
    rowNewJobs_fresh hregistrySource row hunused _ _
  have hnotnew : ∀ key ∈ registry.registered,
      key ∉ MainRowOperation.newJobs before registry.registered row longSide hfit x y swapped := Finset.disjoint_left.mp hfresh
  apply registerGeometry_waitingCorrespondence created
  intro key hjob hregistered
  have heq : key ∈ (MainRowOperation.startAndSplit before registry.registered row longSide hfit
      x y swapped theta ht₀ ht₁).active ↔ key ∈ before.active := by
    rw [MainRowOperation.startAndSplit_job_mem_iff _ _ _ _ _ _ _ _ _ _ _ key hjob]
    exact or_iff_left (hnotnew key hregistered)
  constructor
  · rw [heq]
    exact (hcorrespondence key hjob).1.trans (and_iff_right hregistered)
  · intro hafter
    have hold := heq.mp hafter
    have hne : key ≠ .primary := by
      intro heq
      subst key
      exact hjob
    rw [MainRowOperation.startAndSplit_old_rectangle hstateSource _ _ _ _ _ _ _ _ _ _ hunused hold hne]
    exact (hcorrespondence key hjob).2 hold

theorem inherited_transaction_materialized {registry : Registry} {before : State} {mainReserved : Finset ℕ}
    (hsources : registry.MaterializedSources before mainReserved)
    (hcomplete : registry.MaterializedComplete before mainReserved)
    (parent : PieceId) (hparent : parent.IsJob) (hregistered : parent ∈ registry.registered)
    (row : RowOperation.PrescribedRow)
    (hassigned : (registry.records parent).assignment = some (rowMembers row))
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) (created : ℕ) :
    let after := RowOperation.startAndSplit before registry.registered parent row x y swapped theta ht₀ ht₁
    let records := (registry.activate parent).registerGeometry after created
    records.MaterializedSources after mainReserved ∧ records.MaterializedComplete after mainReserved := by
  dsimp only
  have h := activate_materialized hsources hcomplete hregistered hassigned
    (after := RowOperation.startAndSplit before registry.registered parent row x y swapped theta ht₀ ht₁)
    (fun n => by rw [RowOperation.startAndSplit_tile_mem_iff _ _ _ hparent, mem_rowMembers])
  exact registerGeometry_materialized h.1 h.2 created

theorem main_transaction_materialized {registry : Registry} {before : State} {mainReserved : Finset ℕ}
    (hsources : registry.MaterializedSources before mainReserved)
    (hcomplete : registry.MaterializedComplete before mainReserved)
    (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) (created : ℕ) :
    let after := MainRowOperation.startAndSplit before registry.registered row longSide hfit x y swapped theta ht₀ ht₁
    let records := registry.registerGeometry after created
    records.MaterializedSources after (mainReserved ∪ rowMembers row) ∧
      records.MaterializedComplete after (mainReserved ∪ rowMembers row) := by
  dsimp only
  have h := main_row_materialized hsources hcomplete
    (after := MainRowOperation.startAndSplit before registry.registered row longSide hfit x y swapped theta ht₀ ht₁)
    (members := rowMembers row)
    (fun n => by rw [MainRowOperation.startAndSplit_tile_mem_iff, mem_rowMembers])
  exact registerGeometry_materialized h.1 h.2 created

end

end TailPacking.Scheduling.Registry
