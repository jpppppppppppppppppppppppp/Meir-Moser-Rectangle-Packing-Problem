import ProofFormalization.RegistryGeometry
import ProofFormalization.RectangleOrientation

/-!
# Materializing the actual allocated finite set

The inherited row uses exactly its assigned indices, in increasing order.
No substitute allocation is chosen in this conversion.
-/

namespace TailPacking.Scheduling.JobRecord

open Set PackingState

noncomputable section

theorem assigned_card {job : JobRecord} (hvalid : job.Valid) {indices : Finset ℕ}
    (hassigned : job.assignment = some indices) : indices.card = job.demand := by
  have h := hvalid.2.2.2.2
  rw [hassigned] at h
  exact h.1

theorem assigned_admissible {job : JobRecord} (hvalid : job.Valid) {indices : Finset ℕ}
    (hassigned : job.assignment = some indices) : (↑indices : Set ℕ) ⊆ Windows.admissible job.height := by
  have h := hvalid.2.2.2.2
  rw [hassigned] at h
  exact h.2

def allocatedProcessedRow {job : JobRecord} (hvalid : job.Valid) {indices : Finset ℕ}
    (hassigned : job.assignment = some indices) (hscale : InheritedRows.InheritedScale job.height)
    (hnatural : job.width ≤ 16 * job.height ^ (4 / 5 : ℝ)) : RowPacking.ProcessedRow := by
  have hcard : indices.card = InheritedRows.inheritedDemand job.width job.height :=
    assigned_card hvalid hassigned
  apply InheritedRows.materializeInheritedRow hvalid.1 hvalid.2.1 hscale hnatural
    (MainRows.orderedIndices indices)
  · intro j hj
    exact assigned_admissible hvalid hassigned (MainRows.orderedIndices_mem indices (by omega))
  · rw [← hcard]
    exact MainRows.orderedIndices_injective indices

def allocatedRow {job : JobRecord} (hvalid : job.Valid) {indices : Finset ℕ}
    (hassigned : job.assignment = some indices) (hscale : InheritedRows.InheritedScale job.height)
    (hnatural : job.width ≤ 16 * job.height ^ (4 / 5 : ℝ)) : RowOperation.PrescribedRow :=
  RowOperation.PrescribedRow.ofProcessed (allocatedProcessedRow hvalid hassigned hscale hnatural)

theorem allocatedRow_dimensions {job : JobRecord} (hvalid : job.Valid) {indices : Finset ℕ}
    (hassigned : job.assignment = some indices) (hscale : InheritedRows.InheritedScale job.height)
    (hnatural : job.width ≤ 16 * job.height ^ (4 / 5 : ℝ)) :
    (allocatedRow hvalid hassigned hscale hnatural).W = job.width ∧
      (allocatedRow hvalid hassigned hscale hnatural).H = job.height ∧
      (allocatedRow hvalid hassigned hscale hnatural).demand = indices.card := by
  exact ⟨rfl, rfl, (assigned_card hvalid hassigned).symm⟩

theorem allocatedRow_members {job : JobRecord} (hvalid : job.Valid) {indices : Finset ℕ}
    (hassigned : job.assignment = some indices) (hscale : InheritedRows.InheritedScale job.height)
    (hnatural : job.width ≤ 16 * job.height ^ (4 / 5 : ℝ)) :
    rowMembers (allocatedRow hvalid hassigned hscale hnatural) = indices := by
  have hcard := (allocatedRow_dimensions hvalid hassigned hscale hnatural).2.2
  ext n
  rw [mem_rowMembers]
  constructor
  · rintro ⟨j, hj⟩
    have hjcard : (j : ℕ) < indices.card := by rw [← hcard]; exact j.isLt
    exact hj ▸ MainRows.orderedIndices_mem indices hjcard
  · intro hn
    obtain ⟨j, hj, heq⟩ := MainRows.orderedIndices_surjective indices hn
    refine ⟨⟨j, by rwa [hcard]⟩, ?_⟩
    exact heq

theorem allocatedRow_first {job : JobRecord} (hvalid : job.Valid) {indices : Finset ℕ}
    (hassigned : job.assignment = some indices) (hscale : InheritedRows.InheritedScale job.height)
    (hnatural : job.width ≤ 16 * job.height ^ (4 / 5 : ℝ)) {N : ℕ}
    (hN : N ∈ indices) (hfirst : ∀ i ∈ indices, N ≤ i) :
    (allocatedRow hvalid hassigned hscale hnatural).indices 0 = N :=
  MainRows.orderedIndices_first indices hN hfirst

theorem allocatedRow_admissible {job : JobRecord} (hvalid : job.Valid) {indices : Finset ℕ}
    (hassigned : job.assignment = some indices) (hscale : InheritedRows.InheritedScale job.height)
    (hnatural : job.width ≤ 16 * job.height ^ (4 / 5 : ℝ)) :
    ∀ j < (allocatedRow hvalid hassigned hscale hnatural).demand,
      (allocatedRow hvalid hassigned hscale hnatural).indices j ∈ Windows.admissible job.height := by
  intro j hj
  apply assigned_admissible hvalid hassigned
  have hcard := (allocatedRow_dimensions hvalid hassigned hscale hnatural).2.2
  exact MainRows.orderedIndices_mem indices (by omega)

theorem allocatedRow_endpoint_bounds {job : JobRecord} (hvalid : job.Valid) {indices : Finset ℕ}
    (hassigned : job.assignment = some indices) (hscale : InheritedRows.InheritedScale job.height)
    (hnatural : job.width ≤ 16 * job.height ^ (4 / 5 : ℝ)) :
    (1 / 8 : ℝ) * job.height ^ (5 / 4 : ℝ) ≤
        (allocatedRow hvalid hassigned hscale hnatural).endpoint ∧
      (allocatedRow hvalid hassigned hscale hnatural).endpoint ≤ (1 + Geometry.eta) * job.height := by
  exact InheritedRows.inherited_endpoint_bounds hvalid.1 hvalid.2.1 hscale hnatural
    (MainRows.orderedIndices indices) (allocatedRow_admissible hvalid hassigned hscale hnatural)

end

end TailPacking.Scheduling.JobRecord
