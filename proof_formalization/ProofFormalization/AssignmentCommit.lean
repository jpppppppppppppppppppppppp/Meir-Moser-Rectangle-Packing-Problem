import ProofFormalization.PhysicalState
import ProofFormalization.ActualJobAllocation

/-!
# Completing an allocation without activating its geometry

The assignment is stored at the allocation deadline. The parent stays waiting
until its first actually assigned index. These two operations are distinct.
-/

namespace TailPacking.Scheduling.Registry

open Set PackingState

noncomputable section

def assign (registry : Registry) (key : PieceId) (indices : Finset ℕ) : Registry :=
  { registry with records := Function.update registry.records key ((registry.records key).assign indices) }

theorem assign_record (registry : Registry) (key : PieceId) (indices : Finset ℕ) :
    (registry.assign key indices).records key = (registry.records key).assign indices := by
  simp [assign]

theorem assign_other_record (registry : Registry) (key : PieceId) (indices : Finset ℕ)
    {other : PieceId} (hne : other ≠ key) :
    (registry.assign key indices).records other = registry.records other := by
  simp [assign, hne]

theorem assign_started (registry : Registry) (key other : PieceId) (indices : Finset ℕ) :
    ((registry.assign key indices).records other).started = (registry.records other).started := by
  by_cases heq : other = key <;> simp [assign, heq, JobRecord.assign]

theorem assignment_preserves_loads (registry : Registry) (key : PieceId) (indices : Finset ℕ) (N : ℕ) :
    (registry.assign key indices).principalLoad N = registry.principalLoad N ∧
      (registry.assign key indices).endpointLoad N = registry.endpointLoad N := by
  constructor <;> apply Finset.sum_congr rfl <;> intro other hother <;>
    by_cases heq : other = key
  all_goals
    cases other <;> simp [assign, heq, JobRecord.assign]

theorem assign_allValid {registry : Registry} (h : registry.AllValid)
    (key : PieceId) (hkey : key ∈ registry.registered) (indices : Finset ℕ)
    (hcard : indices.card = (registry.records key).demand)
    (hwindow : (↑indices : Set ℕ) ⊆ Windows.admissible (registry.records key).height) :
    (registry.assign key indices).AllValid := by
  intro other hother
  by_cases heq : other = key
  · subst other
    rw [assign_record]
    exact JobRecord.assign_valid (h key hkey) indices hcard hwindow
  · rw [assign_other_record registry key indices heq]
    exact h other hother

theorem assign_respectsLabels {registry : Registry} {label : ℕ → IndexLabel}
    (h : registry.RespectsLabels label) (key : PieceId) (indices : Finset ℕ)
    (hlabels : ∀ i ∈ indices, label i = .inherited key) :
    (registry.assign key indices).RespectsLabels label := by
  intro other hother assigned hassigned i hi
  by_cases heq : other = key
  · subst other
    rw [assign_record] at hassigned
    have heqSets : indices = assigned := Option.some.inj hassigned
    subst assigned
    exact hlabels i hi
  · rw [assign_other_record registry key indices heq] at hassigned
    exact h other hother assigned hassigned i hi

theorem assign_waitingCorrespondence {registry : Registry} {state : State}
    (h : registry.WaitingCorrespondence state) (key : PieceId) (indices : Finset ℕ) :
    (registry.assign key indices).WaitingCorrespondence state := by
  intro other hjob
  by_cases heq : other = key
  · subst other
    simpa only [assign, Function.update_self, JobRecord.assign] using h key hjob
  · simpa only [assign, Function.update_of_ne heq] using h other hjob

theorem assign_pending {registry : Registry} {N : ℕ} (h : registry.Pending N)
    (key : PieceId) (hkey : key ∈ registry.registered) (indices : Finset ℕ)
    (hnotstarted : (registry.records key).started = false)
    (hnone : (registry.records key).assignment = none)
    (hwindow : (↑indices : Set ℕ) ⊆ Windows.admissible (registry.records key).height) :
    (registry.assign key indices).Pending N := by
  intro other hother hstarted
  rw [assign_started] at hstarted
  by_cases heq : other = key
  · subst other
    rw [assign_record]
    refine ⟨hnotstarted, ?_⟩
    have hp := (h key hkey hnotstarted).2
    rw [hnone] at hp
    intro i hi
    exact hp.trans (Nat.sInf_le (hwindow hi))
  · rw [assign_other_record registry key indices heq]
    exact h other hother hstarted

theorem assign_materialized {registry : Registry} {state : State} {mainReserved : Finset ℕ}
    (hsources : registry.MaterializedSources state mainReserved)
    (hcomplete : registry.MaterializedComplete state mainReserved)
    (key : PieceId) (indices : Finset ℕ) (hnotstarted : (registry.records key).started = false) :
    (registry.assign key indices).MaterializedSources state mainReserved ∧
      (registry.assign key indices).MaterializedComplete state mainReserved := by
  constructor
  · intro i hi
    rcases hsources i hi with hm | ⟨other, hother, hstarted, assigned, hassigned, himem⟩
    · exact Or.inl hm
    · have hne : other ≠ key := by
        intro heq
        subst other
        rw [hnotstarted] at hstarted
        contradiction
      refine Or.inr ⟨other, hother, ?_, assigned, ?_, himem⟩
      · rw [assign_started]
        exact hstarted
      · rw [assign_other_record registry key indices hne]
        exact hassigned
  · refine ⟨hcomplete.1, ?_⟩
    intro other hother hstarted assigned hassigned i hi
    rw [assign_started] at hstarted
    have hne : other ≠ key := by
      intro heq
      subst other
      rw [hnotstarted] at hstarted
      contradiction
    rw [assign_other_record registry key indices hne] at hassigned
    exact hcomplete.2 other hother hstarted assigned hassigned i hi

end

end TailPacking.Scheduling.Registry

namespace TailPacking.Physical.State

open Set PackingState Scheduling

noncomputable section

def commitAssignment (state : Physical.State) (key : PieceId) (indices : Finset ℕ) : Physical.State :=
  { state with registry := state.registry.assign key indices }

theorem commitAssignment_core {m : ℕ} {state : Physical.State} (h : state.Core m)
    (key : PieceId) (hkey : key ∈ state.registry.registered) (indices : Finset ℕ)
    (hnotstarted : (state.registry.records key).started = false)
    (hnone : (state.registry.records key).assignment = none)
    (hcard : indices.card = (state.registry.records key).demand)
    (hwindow : (↑indices : Set ℕ) ⊆ Windows.admissible (state.registry.records key).height)
    (hlabels : ∀ i ∈ indices, state.labels i = .inherited key) :
    (state.commitAssignment key indices).Core m := by
  have hmat := Registry.assign_materialized h.materialized_sources h.materialized_complete key indices hnotstarted
  exact ⟨h.cursor_lower, h.partition, h.placed_prefix, h.no_earlier, h.source_tracked, h.job_geometry,
    h.registered_sources, h.jobs_only, Registry.assign_allValid h.valid_records key hkey indices hcard hwindow,
    Registry.assign_waitingCorrespondence h.waiting key indices,
    Registry.assign_pending h.pending key hkey indices hnotstarted hnone hwindow,
    Registry.assign_respectsLabels h.labels_respected key indices hlabels, h.main_labels, hmat.1, hmat.2⟩

/-- The label and window conditions are automatic for the literal assignment
filter. Its exact demand is supplied by the proved complete-bin quota count. -/
theorem commit_actualAssignment_core {m : ℕ} {state : Physical.State} (h : state.Core m)
    (key : PieceId) (hkey : key ∈ state.registry.registered)
    (hnotstarted : (state.registry.records key).started = false)
    (hnone : (state.registry.records key).assignment = none)
    (hcard : (ActualJobAllocation.assignment state.labels m (state.registry.records key) key).card =
      (state.registry.records key).demand) :
    (state.commitAssignment key (ActualJobAllocation.assignment state.labels m (state.registry.records key) key)).Core m := by
  apply commitAssignment_core h key hkey _ hnotstarted hnone hcard
  · exact ActualJobAllocation.assignment_subset_window _ _ _ _ (h.valid_records key hkey)
  · intro i hi
    exact (Finset.mem_filter.mp hi).2

end

end TailPacking.Physical.State
