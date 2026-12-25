import ProofFormalization.Scheduling
import ProofFormalization.SourceTracking

/-!
# Registry operations and their materialization invariants

The persistent registry and the geometric partition are updated separately.
These lemmas connect their concrete updates without identifying the two ledgers.
-/

namespace TailPacking.Scheduling

open Set PackingState

noncomputable section

namespace JobRecord

def fresh (rectangle : Rectangle) (created : ℕ) : JobRecord :=
  ⟨rectangle.longSide, rectangle.shortSide, created, none, false⟩

theorem fresh_valid (rectangle : Rectangle) (created : ℕ)
    (hgeometry : rectangle.NaturalJob) (hscale : InheritedRows.InheritedScale rectangle.shortSide) :
    (fresh rectangle created).Valid := by
  have horder : rectangle.shortSide ≤ rectangle.longSide := min_le_max
  have hdemand := InheritedRows.inherited_demand_bounds hgeometry.1 horder hscale
  have hwindow := Windows.uniform_window_estimates rectangle.shortSide hgeometry.1 hscale.window
  refine ⟨hgeometry.1, horder, ?_, hwindow.nonempty, trivial⟩
  change 0 < InheritedRows.inheritedDemand rectangle.longSide rectangle.shortSide
  exact hdemand.1

theorem fresh_pending (rectangle : Rectangle) (created N : ℕ)
    (hdeadline : N ≤ Jobs.windowFirst rectangle.shortSide) :
    (fresh rectangle created).PendingAt N := ⟨rfl, hdeadline⟩

end JobRecord

def rowMembers (row : RowOperation.PrescribedRow) : Finset ℕ :=
  (Finset.range row.demand).image row.indices

theorem mem_rowMembers (row : RowOperation.PrescribedRow) (n : ℕ) :
    n ∈ rowMembers row ↔ ∃ j : Fin row.demand, row.indices j = n := by
  constructor
  · intro hn
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hn
    exact ⟨⟨j, Finset.mem_range.mp hj⟩, heq⟩
  · rintro ⟨j, hj⟩
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr j.isLt, hj⟩

namespace Registry

theorem activate_assignment (registry : Registry) (key other : PieceId) :
    ((registry.activate key).records other).assignment = (registry.records other).assignment := by
  by_cases h : other = key <;> simp [activate, h, JobRecord.activate]

theorem activate_started (registry : Registry) (key : PieceId) :
    ((registry.activate key).records key).started = true := by simp [activate, JobRecord.activate]

theorem activate_other_started (registry : Registry) {key other : PieceId} (hne : other ≠ key) :
    ((registry.activate key).records other).started = (registry.records other).started := by
  simp [activate, hne]

theorem activate_keeps_started {registry : Registry} {key other : PieceId}
    (h : (registry.records other).started = true) :
    ((registry.activate key).records other).started = true := by
  by_cases heq : other = key
  · subst other
    exact activate_started registry key
  · rw [activate_other_started registry heq]
    exact h

theorem activate_respectsLabels {registry : Registry} {label : ℕ → IndexLabel}
    (h : registry.RespectsLabels label) (key : PieceId) : (registry.activate key).RespectsLabels label := by
  intro other hother indices hassigned i hi
  rw [activate_assignment] at hassigned
  exact h other hother indices hassigned i hi

theorem activate_materialized {registry : Registry} {before after : State} {mainReserved : Finset ℕ}
    (hsources : registry.MaterializedSources before mainReserved)
    (hcomplete : registry.MaterializedComplete before mainReserved)
    {key : PieceId} (hkey : key ∈ registry.registered) {indices : Finset ℕ}
    (hassigned : (registry.records key).assignment = some indices)
    (htiles : ∀ i : ℕ, PieceId.tile i ∈ after.active ↔ PieceId.tile i ∈ before.active ∨ i ∈ indices) :
    (registry.activate key).MaterializedSources after mainReserved ∧
      (registry.activate key).MaterializedComplete after mainReserved := by
  constructor
  · intro i hi
    rcases (htiles i).mp hi with hold | hnew
    · rcases hsources i hold with hm | ⟨other, hother, hstarted, others, ha, himem⟩
      · exact Or.inl hm
      · exact Or.inr ⟨other, hother, activate_keeps_started hstarted, others,
          (activate_assignment registry key other).trans ha, himem⟩
    · exact Or.inr ⟨key, hkey, activate_started registry key, indices,
        (activate_assignment registry key key).trans hassigned, hnew⟩
  · constructor
    · intro i hi
      exact (htiles i).mpr (Or.inl (hcomplete.1 i hi))
    · intro other hother hstarted others ha i hi
      rw [activate_assignment] at ha
      by_cases heq : other = key
      · subst other
        have heqIndices : others = indices := Option.some.inj (ha.symm.trans hassigned)
        subst others
        exact (htiles i).mpr (Or.inr hi)
      · rw [activate_other_started registry heq] at hstarted
        exact (htiles i).mpr (Or.inl (hcomplete.2 other hother hstarted others ha i hi))

theorem main_row_materialized {registry : Registry} {before after : State}
    {mainReserved members : Finset ℕ}
    (hsources : registry.MaterializedSources before mainReserved)
    (hcomplete : registry.MaterializedComplete before mainReserved)
    (htiles : ∀ i : ℕ, PieceId.tile i ∈ after.active ↔ PieceId.tile i ∈ before.active ∨ i ∈ members) :
    registry.MaterializedSources after (mainReserved ∪ members) ∧
      registry.MaterializedComplete after (mainReserved ∪ members) := by
  constructor
  · intro i hi
    rcases (htiles i).mp hi with hold | hnew
    · rcases hsources i hold with hm | hr
      · exact Or.inl (Finset.mem_union_left _ hm)
      · exact Or.inr hr
    · exact Or.inl (Finset.mem_union_right _ hnew)
  · constructor
    · intro i hi
      rcases Finset.mem_union.mp hi with hold | hnew
      · exact (htiles i).mpr (Or.inl (hcomplete.1 i hold))
      · exact (htiles i).mpr (Or.inr hnew)
    · intro key hkey hstarted indices ha i hi
      exact (htiles i).mpr (Or.inl (hcomplete.2 key hkey hstarted indices ha i hi))

theorem inherited_row_materialized {registry : Registry} {state : State} {mainReserved : Finset ℕ}
    (hsources : registry.MaterializedSources state mainReserved)
    (hcomplete : registry.MaterializedComplete state mainReserved)
    (parent : PieceId) (hparent : parent.IsJob) (hregistered : parent ∈ registry.registered)
    (row : RowOperation.PrescribedRow)
    (hassigned : (registry.records parent).assignment = some (rowMembers row))
    (x y : ℝ) (swapped : Bool) (endpointId : ℕ) :
    (registry.activate parent).MaterializedSources
        (RowOperation.start state parent row x y swapped endpointId) mainReserved ∧
      (registry.activate parent).MaterializedComplete
        (RowOperation.start state parent row x y swapped endpointId) mainReserved := by
  apply activate_materialized hsources hcomplete hregistered hassigned
  intro n
  rw [RowOperation.start_tile_mem_iff state parent hparent, mem_rowMembers]

theorem main_start_materialized {registry : Registry} {state : State} {mainReserved : Finset ℕ}
    (hsources : registry.MaterializedSources state mainReserved)
    (hcomplete : registry.MaterializedComplete state mainReserved)
    (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (endpointId : ℕ) :
    registry.MaterializedSources
        (MainRowOperation.start state row longSide hfit x y swapped endpointId) (mainReserved ∪ rowMembers row) ∧
      registry.MaterializedComplete
        (MainRowOperation.start state row longSide hfit x y swapped endpointId) (mainReserved ∪ rowMembers row) := by
  apply main_row_materialized hsources hcomplete
  intro n
  rw [MainRowOperation.start_tile_mem_iff, mem_rowMembers]

theorem split_materialized {registry : Registry} {state : State} {mainReserved : Finset ℕ}
    (hsources : registry.MaterializedSources state mainReserved)
    (hcomplete : registry.MaterializedComplete state mainReserved)
    (parent : PieceId) (hparent : parent.IsJob) (H e theta : ℝ)
    (hH : 0 ≤ H) (he : 0 ≤ e) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (x y : ℝ) (swapped : Bool) (leftId rightId : ℕ) :
    registry.MaterializedSources
        (EndpointOperation.split state parent H e theta hH he ht₀ ht₁ x y swapped leftId rightId) mainReserved ∧
      registry.MaterializedComplete
        (EndpointOperation.split state parent H e theta hH he ht₀ ht₁ x y swapped leftId rightId) mainReserved := by
  have htiles := EndpointOperation.split_tile_mem_iff state parent hparent H e theta hH he ht₀ ht₁
    x y swapped leftId rightId
  refine ⟨fun i hi => hsources i ((htiles i).mp hi), ?_, ?_⟩
  · intro i hi
    exact (htiles i).mpr (hcomplete.1 i hi)
  · intro key hkey hstarted indices ha i hi
    exact (htiles i).mpr (hcomplete.2 key hkey hstarted indices ha i hi)

def extend (registry : Registry) (newKeys : Finset PieceId) (newRecords : PieceId → JobRecord) : Registry :=
  ⟨registry.registered ∪ newKeys, fun key => if key ∈ newKeys then newRecords key else registry.records key⟩

theorem extend_old_record (registry : Registry) (newKeys : Finset PieceId) (newRecords : PieceId → JobRecord)
    {key : PieceId} (hkey : key ∉ newKeys) :
    ((registry.extend newKeys newRecords).records key) = registry.records key := by simp [extend, hkey]

theorem extend_new_record (registry : Registry) (newKeys : Finset PieceId) (newRecords : PieceId → JobRecord)
    {key : PieceId} (hkey : key ∈ newKeys) :
    ((registry.extend newKeys newRecords).records key) = newRecords key := by simp [extend, hkey]

theorem extend_materialized {registry : Registry} {state : State} {mainReserved : Finset ℕ}
    (hsources : registry.MaterializedSources state mainReserved)
    (hcomplete : registry.MaterializedComplete state mainReserved)
    (newKeys : Finset PieceId) (newRecords : PieceId → JobRecord)
    (hfresh : Disjoint registry.registered newKeys)
    (hnotstarted : ∀ key ∈ newKeys, (newRecords key).started = false) :
    (registry.extend newKeys newRecords).MaterializedSources state mainReserved ∧
      (registry.extend newKeys newRecords).MaterializedComplete state mainReserved := by
  have hold : ∀ key ∈ registry.registered, key ∉ newKeys := Finset.disjoint_left.mp hfresh
  constructor
  · intro i hi
    rcases hsources i hi with hm | ⟨key, hkey, hstarted, indices, ha, himem⟩
    · exact Or.inl hm
    · refine Or.inr ⟨key, Finset.mem_union_left _ hkey, ?_, indices, ?_, himem⟩
      · rw [extend_old_record registry newKeys newRecords (hold key hkey)]
        exact hstarted
      · rw [extend_old_record registry newKeys newRecords (hold key hkey)]
        exact ha
  · refine ⟨hcomplete.1, ?_⟩
    intro key hkey hstarted indices ha i hi
    by_cases hnew : key ∈ newKeys
    · rw [extend_new_record registry newKeys newRecords hnew, hnotstarted key hnew] at hstarted
      contradiction
    · have holdkey : key ∈ registry.registered := (Finset.mem_union.mp hkey).resolve_right hnew
      rw [extend_old_record registry newKeys newRecords hnew] at hstarted ha
      exact hcomplete.2 key holdkey hstarted indices ha i hi

end Registry

end

end TailPacking.Scheduling
