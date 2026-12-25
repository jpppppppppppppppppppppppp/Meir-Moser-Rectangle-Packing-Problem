import ProofFormalization.ProtocolTransitions

/-!
# Synchronizing persistent records with waiting geometric jobs

A record is never removed. Its `started` flag is therefore essential: only
unstarted records correspond to members of the current geometric partition.
New records are read from the actual rectangles created by an operation.
-/

namespace TailPacking.Scheduling

open Set PackingState

noncomputable section

namespace Registry

def JobsOnly (registry : Registry) : Prop :=
  ∀ key ∈ registry.registered, key.IsJob

def AllValid (registry : Registry) : Prop :=
  ∀ key ∈ registry.registered, (registry.records key).Valid

def SourceTracked (registry : Registry) (state : State) : Prop :=
  ∀ n : ℕ, PieceId.principal n ∈ registry.registered → PieceId.tile n ∈ state.active

def WaitingCorrespondence (registry : Registry) (state : State) : Prop :=
  ∀ key, key.IsJob →
    (key ∈ state.active ↔ key ∈ registry.registered ∧ (registry.records key).started = false) ∧
      (key ∈ state.active →
        (registry.records key).width = (state.rectangles key).longSide ∧
        (registry.records key).height = (state.rectangles key).shortSide)

def Pending (registry : Registry) (N : ℕ) : Prop :=
  ∀ key ∈ registry.registered, (registry.records key).started = false →
    (registry.records key).PendingAt N

theorem waitingCorrespondence_matchesWaiting {registry : Registry} {state : State} {N : ℕ}
    (hcorrespondence : registry.WaitingCorrespondence state) (hvalid : registry.AllValid)
    (hpending : registry.Pending N) : registry.MatchesWaiting state N := by
  intro key hactive hjob
  obtain ⟨hregistered, hstarted⟩ := (hcorrespondence key hjob).1.mp hactive
  exact ⟨hregistered, hvalid key hregistered, hpending key hregistered hstarted,
    ((hcorrespondence key hjob).2 hactive).2⟩

theorem sourceTracked_principal_fresh {registry : Registry} {state : State}
    (h : registry.SourceTracked state) {n : ℕ} (htile : PieceId.tile n ∉ state.active) :
    PieceId.principal n ∉ registry.registered := fun hregistered => htile (h n hregistered)

theorem activate_allValid {registry : Registry} (h : registry.AllValid) (key : PieceId) :
    (registry.activate key).AllValid := by
  intro other hother
  by_cases heq : other = key
  · subst other
    simpa only [activate, Function.update_self] using JobRecord.activate_valid (h key hother)
  · simpa only [activate, Function.update_of_ne heq] using h other hother

theorem extend_respectsLabels {registry : Registry} {label : ℕ → IndexLabel}
    (h : registry.RespectsLabels label) (newKeys : Finset PieceId) (newRecords : PieceId → JobRecord)
    (hnone : ∀ key ∈ newKeys, (newRecords key).assignment = none) :
    (registry.extend newKeys newRecords).RespectsLabels label := by
  intro key hkey indices hassigned i hi
  by_cases hnew : key ∈ newKeys
  · rw [extend_new_record registry newKeys newRecords hnew, hnone key hnew] at hassigned
    contradiction
  · rw [extend_old_record registry newKeys newRecords hnew] at hassigned
    exact h key ((Finset.mem_union.mp hkey).resolve_right hnew) indices hassigned i hi

theorem extend_allValid {registry : Registry} (h : registry.AllValid)
    (newKeys : Finset PieceId) (newRecords : PieceId → JobRecord)
    (hnewValid : ∀ key ∈ newKeys, (newRecords key).Valid) :
    (registry.extend newKeys newRecords).AllValid := by
  intro key hkey
  by_cases hnew : key ∈ newKeys
  · rw [extend_new_record registry newKeys newRecords hnew]
    exact hnewValid key hnew
  · rw [extend_old_record registry newKeys newRecords hnew]
    exact h key ((Finset.mem_union.mp hkey).resolve_right hnew)

theorem extend_jobsOnly {registry : Registry} (h : registry.JobsOnly)
    (newKeys : Finset PieceId) (newRecords : PieceId → JobRecord)
    (hnewJobs : ∀ key ∈ newKeys, key.IsJob) :
    (registry.extend newKeys newRecords).JobsOnly := by
  intro key hkey
  rcases Finset.mem_union.mp hkey with hold | hnew
  · exact h key hold
  · exact hnewJobs key hnew

/-- Register precisely the new waiting job rectangles. Already registered
parents remain in the persistent ledger even after activation. -/
def newGeometryKeys (registry : Registry) (after : State) : Finset PieceId := by
  classical
  exact after.active.filter PieceId.IsJob \ registry.registered

def registerGeometry (registry : Registry) (after : State) (created : ℕ) : Registry :=
  registry.extend (registry.newGeometryKeys after) (fun key => JobRecord.fresh (after.rectangles key) created)

theorem mem_newGeometryKeys (registry : Registry) (after : State) (key : PieceId) :
    key ∈ registry.newGeometryKeys after ↔
      key ∈ after.active ∧ key.IsJob ∧ key ∉ registry.registered := by
  classical
  simp only [newGeometryKeys, Finset.mem_sdiff, Finset.mem_filter, and_assoc]

theorem newGeometryKeys_fresh (registry : Registry) (after : State) :
    Disjoint registry.registered (registry.newGeometryKeys after) := by
  apply Finset.disjoint_left.mpr
  intro key hregistered hnew
  exact ((mem_newGeometryKeys registry after key).mp hnew).2.2 hregistered

theorem registerGeometry_allValid {registry : Registry} (hvalid : registry.AllValid)
    (after : State) (created : ℕ) (hgeometry : after.JobGeometry)
    (hscale : ∀ key ∈ registry.newGeometryKeys after,
      InheritedRows.InheritedScale (after.rectangles key).shortSide) :
    (registry.registerGeometry after created).AllValid := by
  apply extend_allValid hvalid
  intro key hkey
  obtain ⟨hactive, hjob, _⟩ := (mem_newGeometryKeys registry after key).mp hkey
  exact JobRecord.fresh_valid _ _ (hgeometry.naturalJobs key hactive hjob) (hscale key hkey)

theorem registerGeometry_respectsLabels {registry : Registry} {label : ℕ → IndexLabel}
    (h : registry.RespectsLabels label) (after : State) (created : ℕ) :
    (registry.registerGeometry after created).RespectsLabels label :=
  extend_respectsLabels h _ _ (fun _ _ => rfl)

theorem registerGeometry_jobsOnly {registry : Registry} (h : registry.JobsOnly)
    (after : State) (created : ℕ) : (registry.registerGeometry after created).JobsOnly := by
  apply extend_jobsOnly h
  intro key hkey
  exact ((mem_newGeometryKeys registry after key).mp hkey).2.1

theorem registerGeometry_materialized {registry : Registry} {state : State} {mainReserved : Finset ℕ}
    (hsources : registry.MaterializedSources state mainReserved)
    (hcomplete : registry.MaterializedComplete state mainReserved) (created : ℕ) :
    (registry.registerGeometry state created).MaterializedSources state mainReserved ∧
      (registry.registerGeometry state created).MaterializedComplete state mainReserved :=
  extend_materialized hsources hcomplete _ _ (newGeometryKeys_fresh registry state) (fun _ _ => rfl)

theorem registerGeometry_sourceTracked {registry : Registry} {before after : State}
    (hregistry : registry.SourceTracked before) (hstate : after.SourceTracked)
    (htiles : ∀ n : ℕ, PieceId.tile n ∈ before.active → PieceId.tile n ∈ after.active)
    (created : ℕ) : (registry.registerGeometry after created).SourceTracked after := by
  intro n hn
  rcases Finset.mem_union.mp hn with hold | hnew
  · exact htiles n (hregistry n hold)
  · exact hstate n ((mem_newGeometryKeys registry after (.principal n)).mp hnew).1

/-- The local condition below concerns only old, unstarted records. New
records obtain their dimensions directly from the actual post-operation state. -/
theorem registerGeometry_waitingCorrespondence {registry : Registry} {after : State}
    (created : ℕ)
    (hold : ∀ key, key.IsJob → key ∈ registry.registered →
      (key ∈ after.active ↔ (registry.records key).started = false) ∧
        (key ∈ after.active →
          (registry.records key).width = (after.rectangles key).longSide ∧
          (registry.records key).height = (after.rectangles key).shortSide)) :
    (registry.registerGeometry after created).WaitingCorrespondence after := by
  intro key hjob
  by_cases hregistered : key ∈ registry.registered
  · have hnotnew : key ∉ registry.newGeometryKeys after := by
      intro hnew
      exact ((mem_newGeometryKeys registry after key).mp hnew).2.2 hregistered
    have hrecord := extend_old_record registry (registry.newGeometryKeys after)
      (fun key => JobRecord.fresh (after.rectangles key) created) hnotnew
    change (_ ↔ _ ∧ ((registry.extend _ _).records key).started = false) ∧ _
    rw [hrecord]
    constructor
    · constructor
      · intro hactive
        exact ⟨Finset.mem_union_left _ hregistered, ((hold key hjob hregistered).1).mp hactive⟩
      · intro h
        exact ((hold key hjob hregistered).1).mpr h.2
    · intro hactive
      change ((registry.extend _ _).records key).width = _ ∧ ((registry.extend _ _).records key).height = _
      rw [hrecord]
      exact (hold key hjob hregistered).2 hactive
  · constructor
    · constructor
      · intro hactive
        have hnew := (mem_newGeometryKeys registry after key).mpr ⟨hactive, hjob, hregistered⟩
        refine ⟨Finset.mem_union_right _ hnew, ?_⟩
        change ((registry.extend _ _).records key).started = false
        rw [extend_new_record registry _ _ hnew]
        rfl
      · intro h
        have hnew := (Finset.mem_union.mp h.1).resolve_left hregistered
        exact ((mem_newGeometryKeys registry after key).mp hnew).1
    · intro hactive
      have hnew := (mem_newGeometryKeys registry after key).mpr ⟨hactive, hjob, hregistered⟩
      change ((registry.extend _ _).records key).width = _ ∧ ((registry.extend _ _).records key).height = _
      rw [extend_new_record registry _ _ hnew]
      exact ⟨rfl, rfl⟩

theorem activate_registerGeometry_waitingCorrespondence {registry : Registry} {before after : State}
    (hcorrespondence : registry.WaitingCorrespondence before) (parent : PieceId) (created : ℕ)
    (hactive : ∀ key, key.IsJob → key ∈ registry.registered →
      (key ∈ after.active ↔ key ∈ before.active ∧ key ≠ parent))
    (hrectangles : ∀ key, key.IsJob → key ∈ registry.registered → key ∈ after.active →
      after.rectangles key = before.rectangles key) :
    ((registry.activate parent).registerGeometry after created).WaitingCorrespondence after := by
  apply registerGeometry_waitingCorrespondence
  intro key hjob hregistered
  have hold := hcorrespondence key hjob
  constructor
  · by_cases heq : key = parent
    · subst key
      rw [activate_started]
      simp only [Bool.true_eq_false, iff_false]
      intro ha
      exact ((hactive parent hjob hregistered).mp ha).2 rfl
    · rw [activate_other_started registry heq]
      constructor
      · intro ha
        exact (hold.1.mp ((hactive key hjob hregistered).mp ha).1).2
      · intro hs
        exact (hactive key hjob hregistered).mpr ⟨hold.1.mpr ⟨hregistered, hs⟩, heq⟩
  · intro ha
    have hne := ((hactive key hjob hregistered).mp ha).2
    have hbefore := ((hactive key hjob hregistered).mp ha).1
    rw [hrectangles key hjob hregistered ha]
    simpa only [activate, Function.update_of_ne hne] using hold.2 hbefore

theorem registerGeometry_pending {registry : Registry} {after : State} {N : ℕ}
    (hpending : registry.Pending N) (created : ℕ)
    (hdeadline : ∀ key ∈ registry.newGeometryKeys after,
      N ≤ Jobs.windowFirst (after.rectangles key).shortSide) :
    (registry.registerGeometry after created).Pending N := by
  intro key hkey hstarted
  by_cases hnew : key ∈ registry.newGeometryKeys after
  · change ((registry.extend _ _).records key).PendingAt N
    rw [extend_new_record registry _ _ hnew]
    exact JobRecord.fresh_pending _ _ _ (hdeadline key hnew)
  · have hrecord := extend_old_record registry (registry.newGeometryKeys after)
      (fun key => JobRecord.fresh (after.rectangles key) created) hnew
    change ((registry.extend _ _).records key).PendingAt N
    rw [hrecord]
    change ((registry.extend _ _).records key).started = false at hstarted
    rw [hrecord] at hstarted
    exact hpending key ((Finset.mem_union.mp hkey).resolve_right hnew) hstarted

theorem activate_pending {registry : Registry} {N : ℕ} (h : registry.Pending N) (parent : PieceId) :
    (registry.activate parent).Pending N := by
  intro key hkey hstarted
  by_cases heq : key = parent
  · subst key
    rw [activate_started] at hstarted
    contradiction
  · rw [activate_other_started registry heq] at hstarted
    simpa only [activate, Function.update_of_ne heq] using h key hkey hstarted

/-- At a physical cursor, complete allocation is verified before advancing
past the first window index. This check also applies to still-unassigned jobs. -/
def DeadlinesChecked (registry : Registry) (N : ℕ) : Prop :=
  ∀ key ∈ registry.registered, (registry.records key).started = false →
    (registry.records key).assignment = none → N < Jobs.windowFirst (registry.records key).height

theorem activate_deadlinesChecked {registry : Registry} {N : ℕ}
    (h : registry.DeadlinesChecked N) (parent : PieceId) :
    (registry.activate parent).DeadlinesChecked N := by
  intro key hkey hstarted hnone
  by_cases heq : key = parent
  · subst key
    rw [activate_started] at hstarted
    contradiction
  · rw [activate_other_started registry heq] at hstarted
    rw [activate_assignment] at hnone
    simpa only [activate, Function.update_of_ne heq] using h key hkey hstarted hnone

theorem registerGeometry_deadlinesChecked {registry : Registry} {after : State} {N : ℕ}
    (h : registry.DeadlinesChecked N) (created : ℕ)
    (hnew : ∀ key ∈ registry.newGeometryKeys after, N < Jobs.windowFirst (after.rectangles key).shortSide) :
    (registry.registerGeometry after created).DeadlinesChecked N := by
  intro key hkey hstarted hnone
  by_cases hnewkey : key ∈ registry.newGeometryKeys after
  · change N < Jobs.windowFirst ((registry.extend _ _).records key).height
    rw [extend_new_record registry _ _ hnewkey]
    exact hnew key hnewkey
  · have hrecord := extend_old_record registry (registry.newGeometryKeys after)
      (fun key => JobRecord.fresh (after.rectangles key) created) hnewkey
    change N < Jobs.windowFirst ((registry.extend _ _).records key).height
    rw [hrecord]
    change ((registry.extend _ _).records key).started = false at hstarted
    change ((registry.extend _ _).records key).assignment = none at hnone
    rw [hrecord] at hstarted hnone
    exact h key ((Finset.mem_union.mp hkey).resolve_right hnewkey) hstarted hnone

theorem pending_advance {registry : Registry} {state : State} {mainReserved : Finset ℕ}
    {label : ℕ → IndexLabel} {N : ℕ} (hpending : registry.Pending N)
    (hdeadlines : registry.DeadlinesChecked N) (hlabels : registry.RespectsLabels label)
    (hmaterialized : registry.MaterializedSources state mainReserved)
    (hmain : ∀ i ∈ mainReserved, label i = .main) (hplaced : PieceId.tile N ∈ state.active) :
    registry.Pending (N + 1) := by
  intro key hkey hstarted
  refine ⟨hstarted, ?_⟩
  cases hassigned : (registry.records key).assignment with
  | none =>
      exact hdeadlines key hkey hstarted hassigned
  | some indices =>
      have hold := (hpending key hkey hstarted).2
      rw [hassigned] at hold
      have hfresh := unstarted_assignment_tiles_fresh hlabels hmaterialized hmain hkey hstarted hassigned
      intro i hi
      have hNi := hold i hi
      have hne : i ≠ N := by
        intro heq
        subst i
        exact hfresh N hi hplaced
      omega

def empty (m : ℕ) : Registry := ⟨∅, fun _ => ⟨0, 0, m, none, false⟩⟩

theorem empty_jobsOnly (m : ℕ) : (empty m).JobsOnly := by
  intro key hkey
  simp [empty] at hkey

theorem empty_allValid (m : ℕ) : (empty m).AllValid := by
  intro key hkey
  simp [empty] at hkey

theorem empty_pending (m N : ℕ) : (empty m).Pending N := by
  intro key hkey
  simp [empty] at hkey

theorem empty_waitingCorrespondence (m : ℕ) (side : ℝ) (hs : 0 ≤ side) :
    (empty m).WaitingCorrespondence (State.initial side hs) := by
  intro key hjob
  have hne : key ≠ .primary := by
    intro heq
    subst key
    exact hjob
  simp [State.initial, empty, hne]

theorem empty_sourceTracked (m : ℕ) (state : State) : (empty m).SourceTracked state := by
  intro n hn
  simp [empty] at hn

end Registry

end

end TailPacking.Scheduling
