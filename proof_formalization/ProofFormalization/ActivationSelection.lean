import ProofFormalization.LabelCommit

/-!
# Selecting the actual row at an unplaced physical index

An inherited label is tied to a registered job and its real retained window.
At its deadline the literal assignment has been completed. Together with the
physical invariant this determines the next row without guessing a witness.
-/

namespace TailPacking.Scheduling.Registry

open Set PackingState

noncomputable section

def LabelSources (registry : Registry) (label : ℕ → IndexLabel) (m : ℕ) : Prop :=
  ∀ i key, label i = .inherited key →
    key ∈ registry.registered ∧ i ∈ Bins.retainedWindow m (registry.records key).height

def StartedAssigned (registry : Registry) : Prop :=
  ∀ key ∈ registry.registered, (registry.records key).started = true →
    ∃ assigned : Finset ℕ, (registry.records key).assignment = some assigned

theorem empty_startedAssigned (m : ℕ) : (empty m).StartedAssigned := by
  intro key hkey
  simp [empty] at hkey

theorem activate_startedAssigned {registry : Registry} (h : registry.StartedAssigned)
    (key : PieceId) (indices : Finset ℕ) (hassigned : (registry.records key).assignment = some indices) :
    (registry.activate key).StartedAssigned := by
  intro other hother hstarted
  rw [activate_assignment]
  by_cases heq : other = key
  · subst other
    exact ⟨indices, hassigned⟩
  · rw [activate_other_started registry heq] at hstarted
    exact h other hother hstarted

theorem assign_startedAssigned {registry : Registry} (h : registry.StartedAssigned)
    (key : PieceId) (indices : Finset ℕ) : (registry.assign key indices).StartedAssigned := by
  intro other hother hstarted
  by_cases heq : other = key
  · subst other
    exact ⟨indices, by rw [assign_record]; rfl⟩
  · rw [assign_started] at hstarted
    rw [assign_other_record registry key indices heq]
    exact h other hother hstarted

theorem registerGeometry_startedAssigned {registry : Registry} (h : registry.StartedAssigned)
    (after : State) (created : ℕ) : (registry.registerGeometry after created).StartedAssigned := by
  intro key hkey hstarted
  by_cases hnew : key ∈ registry.newGeometryKeys after
  · change ((registry.extend _ _).records key).started = true at hstarted
    rw [extend_new_record registry _ _ hnew] at hstarted
    cases hstarted
  · have hrecord := extend_old_record registry (registry.newGeometryKeys after)
      (fun key => JobRecord.fresh (after.rectangles key) created) hnew
    change ((registry.extend _ _).records key).started = true at hstarted
    rw [hrecord] at hstarted
    change ∃ assigned, ((registry.extend _ _).records key).assignment = some assigned
    rw [hrecord]
    exact h key ((Finset.mem_union.mp hkey).resolve_right hnew) hstarted

theorem empty_labelSources (m : ℕ) : (empty m).LabelSources (fun _ => .main) m := by
  intro i key heq
  cases heq

theorem empty_canonicalAssignments (m : ℕ) : (empty m).CanonicalAssignments (fun _ => .main) m := by
  intro key hkey
  simp [empty] at hkey

end

end TailPacking.Scheduling.Registry

namespace TailPacking.Physical.State

open Set PackingState Scheduling

noncomputable section

theorem unplaced_main_at_next {m : ℕ} {state : Physical.State}
    (hcore : state.Core m) (hfrontier : state.MainFrontier m)
    (hunplaced : PieceId.tile state.cursor ∉ state.geometry.active)
    (hlabel : state.labels state.cursor = .main) : state.cursor = state.nextMain := by
  by_contra hne
  have hlt : state.cursor < state.nextMain := lt_of_le_of_ne hfrontier.cursor_le_next hne
  have hreserved := hfrontier.earlier_main_reserved state.cursor hcore.cursor_lower hlt hlabel
  exact hunplaced (hcore.materialized_complete.1 state.cursor hreserved)

/-- The current inherited label supplies a nonempty completed allocation;
the current index is its least member and its parent is still geometrically
active. These are conclusions, not hypotheses imposed on row activation. -/
theorem unplaced_inherited_selects_waiting {m : ℕ} {state : Physical.State}
    (hcore : state.Core m) (hsources : state.registry.LabelSources state.labels m)
    (hcanonical : state.registry.CanonicalAssignments state.labels m)
    (hstartedAssigned : state.registry.StartedAssigned)
    (hdeadlines : state.registry.DeadlinesChecked state.cursor)
    (hunplaced : PieceId.tile state.cursor ∉ state.geometry.active)
    (key : PieceId) (hlabel : state.labels state.cursor = .inherited key) :
    key ∈ state.registry.registered ∧ key.IsJob ∧ key ∈ state.geometry.active ∧
      (state.registry.records key).started = false ∧
      ∃ assigned : Finset ℕ, (state.registry.records key).assignment = some assigned ∧
        state.cursor ∈ assigned ∧ ∀ i ∈ assigned, state.cursor ≤ i := by
  have hs := hsources state.cursor key hlabel
  have hvalid := hcore.valid_records key hs.1
  have hmemActual : state.cursor ∈ ActualJobAllocation.assignment state.labels m
      (state.registry.records key) key := Finset.mem_filter.mpr ⟨hs.2, hlabel⟩
  have hwindow : state.cursor ∈ Windows.admissible (state.registry.records key).height :=
    ActualJobAllocation.assignment_subset_window _ _ _ _ hvalid hmemActual
  obtain ⟨assigned, hassigned⟩ : ∃ assigned : Finset ℕ,
      (state.registry.records key).assignment = some assigned := by
    cases heq : (state.registry.records key).assignment with
    | some indices => exact ⟨indices, rfl⟩
    | none =>
      have hnotstarted : (state.registry.records key).started = false := by
        cases hsbool : (state.registry.records key).started
        · rfl
        · obtain ⟨indices, hsome⟩ := hstartedAssigned key hs.1 hsbool
          rw [heq] at hsome
          cases hsome
      have hfirst := hdeadlines key hs.1 hnotstarted heq
      have hle : Jobs.windowFirst (state.registry.records key).height ≤ state.cursor := Nat.sInf_le hwindow
      omega
  have hmem : state.cursor ∈ assigned := by
    rw [hcanonical key hs.1 assigned hassigned]
    exact hmemActual
  have hnotstarted : (state.registry.records key).started = false := by
    cases hsbool : (state.registry.records key).started
    · rfl
    · exact False.elim (hunplaced
        (hcore.materialized_complete.2 key hs.1 hsbool assigned hassigned state.cursor hmem))
  have hjob := hcore.jobs_only key hs.1
  have hactive := (hcore.waiting key hjob).1.mpr ⟨hs.1, hnotstarted⟩
  refine ⟨hs.1, hjob, hactive, hnotstarted, assigned, hassigned, hmem, ?_⟩
  have hpending := (hcore.pending key hs.1 hnotstarted).2
  rw [hassigned] at hpending
  exact hpending

theorem commitAssignment_startedAssigned {state : Physical.State} (h : state.registry.StartedAssigned)
    (key : PieceId) (assigned : Finset ℕ) :
    (state.commitAssignment key assigned).registry.StartedAssigned :=
  Registry.assign_startedAssigned h key assigned

theorem commitInherited_startedAssigned {state : Physical.State} (h : state.registry.StartedAssigned)
    (key : PieceId) (row : RowOperation.PrescribedRow)
    (hassigned : (state.registry.records key).assignment = some (rowMembers row))
    (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) :
    (state.commitInherited key row theta ht₀ ht₁).registry.StartedAssigned :=
  Registry.registerGeometry_startedAssigned (Registry.activate_startedAssigned h key _ hassigned) _ _

theorem commitMain_startedAssigned {state : Physical.State} (h : state.registry.StartedAssigned)
    (row : RowOperation.PrescribedRow) (hfit : row.H ≤ (state.geometry.rectangles .primary).longSide)
    (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) (nextMain : ℕ) :
    (state.commitMain row hfit theta ht₀ ht₁ nextMain).registry.StartedAssigned :=
  Registry.registerGeometry_startedAssigned h _ _

end

end TailPacking.Physical.State
