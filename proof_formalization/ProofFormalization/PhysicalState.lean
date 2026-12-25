import ProofFormalization.RegistryTransactions
import ProofFormalization.AllocatedRows
import ProofFormalization.PrimaryEvolution

/-!
# The physical cursor and its actual geometric and reservation state

The state contains data, not a proof of eventual success. Its invariant is
proved separately for concrete transitions. Advancing the physical cursor
requires the actual tile at that index to have been materialized.
-/

namespace TailPacking.Physical

open Set PackingState Scheduling

noncomputable section

structure State where
  geometry : PackingState.State
  registry : Registry
  labels : ℕ → IndexLabel
  mainReserved : Finset ℕ
  cursor : ℕ
  nextMain : ℕ

namespace State

structure Core (m : ℕ) (state : State) : Prop where
  cursor_lower : m ≤ state.cursor
  partition : state.geometry.Valid (tailSide m)
  placed_prefix : state.geometry.HasPlacedPrefix m state.cursor
  no_earlier : state.geometry.NoEarlierTiles m
  source_tracked : state.geometry.SourceTracked
  job_geometry : state.geometry.JobGeometry
  registered_sources : state.registry.SourceTracked state.geometry
  jobs_only : state.registry.JobsOnly
  valid_records : state.registry.AllValid
  waiting : state.registry.WaitingCorrespondence state.geometry
  pending : state.registry.Pending state.cursor
  labels_respected : state.registry.RespectsLabels state.labels
  main_labels : ∀ i ∈ state.mainReserved, state.labels i = .main
  materialized_sources : state.registry.MaterializedSources state.geometry state.mainReserved
  materialized_complete : state.registry.MaterializedComplete state.geometry state.mainReserved

def initial (m : ℕ) : State :=
  ⟨PackingState.State.initial (tailSide m) (by unfold tailSide; positivity), Registry.empty m,
    fun _ => .main, ∅, m, m⟩

theorem initial_core (m : ℕ) : (initial m).Core m := by
  refine ⟨le_rfl, PackingState.State.initial_valid _ _, PackingState.State.initial_hasPlacedPrefix _ _ _,
    PackingState.State.initial_noEarlierTiles _ _ _, PackingState.State.initial_sourceTracked _ _,
    PackingState.State.initial_jobGeometry _ _, Registry.empty_sourceTracked _ _, Registry.empty_jobsOnly _,
    Registry.empty_allValid _, Registry.empty_waitingCorrespondence _ _ _, Registry.empty_pending _ _, ?_, ?_, ?_, ?_⟩
  · intro key hkey
    simp [initial, Registry.empty] at hkey
  · intro i hi
    simp [initial] at hi
  · exact Registry.initial_materializedSources m (tailSide m) _
  · constructor
    · intro i hi
      simp [initial] at hi
    · intro key hkey
      simp [initial, Registry.empty] at hkey

def advance (state : State) : State := { state with cursor := state.cursor + 1 }

theorem advance_core {m : ℕ} {state : State} (h : state.Core m)
    (htile : PieceId.tile state.cursor ∈ state.geometry.active)
    (hdeadlines : state.registry.DeadlinesChecked state.cursor) : (state.advance).Core m := by
  refine ⟨Nat.le_succ_of_le h.cursor_lower, h.partition, ?_, h.no_earlier, h.source_tracked,
    h.job_geometry, h.registered_sources, h.jobs_only, h.valid_records, h.waiting, ?_,
    h.labels_respected, h.main_labels, h.materialized_sources, h.materialized_complete⟩
  · exact PackingState.State.advance_cursor h.placed_prefix htile
  · exact Registry.pending_advance h.pending hdeadlines h.labels_respected h.materialized_sources
      h.main_labels htile

def inheritedGeometry (state : State) (parent : PieceId) (row : RowOperation.PrescribedRow)
    (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) : PackingState.State :=
  RowOperation.startAndSplit state.geometry state.registry.registered parent row
    (state.geometry.rectangles parent).x (state.geometry.rectangles parent).y
    (state.geometry.rectangles parent).longOrientation theta ht₀ ht₁

def commitInherited (state : State) (parent : PieceId) (row : RowOperation.PrescribedRow)
    (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) : State :=
  { state with
    geometry := state.inheritedGeometry parent row theta ht₀ ht₁
    registry := (state.registry.activate parent).registerGeometry
      (state.inheritedGeometry parent row theta ht₀ ht₁) state.cursor }

theorem inheritedGeometry_tile_mem_iff (state : State) (parent : PieceId) (hparent : parent.IsJob)
    (row : RowOperation.PrescribedRow) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) (n : ℕ) :
    PieceId.tile n ∈ (state.inheritedGeometry parent row theta ht₀ ht₁).active ↔
      PieceId.tile n ∈ state.geometry.active ∨ n ∈ rowMembers row := by
  rw [inheritedGeometry, RowOperation.startAndSplit_tile_mem_iff _ _ _ hparent, mem_rowMembers]

/-- This concrete transaction theorem uses the real assignment and real
parent dimensions. Its small-scale and creation-deadline conditions are the
local analytic facts established by the construction's bootstrap. -/
theorem commitInherited_core {m : ℕ} {state : State} (h : state.Core m)
    (parent : PieceId) (hparent : parent.IsJob) (hactive : parent ∈ state.geometry.active)
    (row : RowOperation.PrescribedRow)
    (hassigned : (state.registry.records parent).assignment = some (rowMembers row))
    (hwidth : row.W = (state.geometry.rectangles parent).longSide)
    (hheight : row.H = (state.geometry.rectangles parent).shortSide)
    (theta : ℝ) (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ))
    (hsmall : row.H ≤ 1) (hindices : ∀ j < row.demand, 16 ≤ row.indices j)
    (hadmissible : ∀ j < row.demand, row.indices j ∈ Windows.admissible row.H)
    (hreserve : (1 / 8 : ℝ) * row.H ^ (5 / 4 : ℝ) ≤ row.endpoint)
    (hendpoint : row.endpoint ≤ (1 + Geometry.eta) * row.H)
    (hscale : ∀ key ∈ (state.registry.activate parent).newGeometryKeys
        (state.inheritedGeometry parent row theta (by linarith) (by linarith)),
      InheritedRows.InheritedScale
        ((state.inheritedGeometry parent row theta (by linarith) (by linarith)).rectangles key).shortSide)
    (hdeadline : ∀ key ∈ (state.registry.activate parent).newGeometryKeys
        (state.inheritedGeometry parent row theta (by linarith) (by linarith)),
      state.cursor ≤ Jobs.windowFirst
        ((state.inheritedGeometry parent row theta (by linarith) (by linarith)).rectangles key).shortSide) :
    (state.commitInherited parent row theta (by linarith) (by linarith)).Core m := by
  let after := state.inheritedGeometry parent row theta (by linarith) (by linarith)
  have hregistered := ((h.waiting parent hparent).1.mp hactive).1
  have hstarted := ((h.waiting parent hparent).1.mp hactive).2
  have hunused : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ state.geometry.active := by
    intro j hj
    exact Registry.unstarted_assignment_tiles_fresh h.labels_respected h.materialized_sources h.main_labels
      hregistered hstarted hassigned _ ((mem_rowMembers row _).mpr ⟨⟨j, hj⟩, rfl⟩)
  have hfuture : ∀ j < row.demand, m ≤ row.indices j := by
    intro j hj
    have hp := (h.pending parent hregistered hstarted).2
    rw [hassigned] at hp
    exact h.cursor_lower.trans (hp _ ((mem_rowMembers row _).mpr ⟨⟨j, hj⟩, rfl⟩))
  have hpartition : after.Valid (tailSide m) :=
    RowOperation.startAndSplit_valid h.partition h.source_tracked state.registry.registered parent hactive row
      _ _ _ theta (by linarith) (by linarith)
      ((state.geometry.rectangles parent).inherited_parent_geometry row hwidth hheight) hunused
  have htracked : after.SourceTracked := RowOperation.startAndSplit_sourceTracked h.source_tracked
    state.registry.registered parent hparent row _ _ _ theta (by linarith) (by linarith)
  have hgeometry : after.JobGeometry := RowOperation.startAndSplit_jobGeometry h.job_geometry
    state.registry.registered parent row _ _ _ theta htLower htUpper hsmall hindices hadmissible hreserve hendpoint
  have hmaterialized := Registry.inherited_transaction_materialized h.materialized_sources h.materialized_complete
    parent hparent hregistered row hassigned (state.geometry.rectangles parent).x
    (state.geometry.rectangles parent).y (state.geometry.rectangles parent).longOrientation
    theta (by linarith) (by linarith) state.cursor
  refine ⟨h.cursor_lower, hpartition, ?_, ?_, htracked, hgeometry, ?_, ?_, ?_, ?_, ?_, ?_,
    h.main_labels, hmaterialized.1, hmaterialized.2⟩
  · intro i hi hlt
    exact (inheritedGeometry_tile_mem_iff state parent hparent row theta (by linarith) (by linarith) i).mpr
      (Or.inl (h.placed_prefix i hi hlt))
  · intro i hi
    rcases (inheritedGeometry_tile_mem_iff state parent hparent row theta (by linarith) (by linarith) i).mp hi with hold | hnew
    · exact h.no_earlier i hold
    · obtain ⟨j, rfl⟩ := (mem_rowMembers row i).mp hnew
      exact hfuture j j.isLt
  · apply Registry.registerGeometry_sourceTracked (registry := state.registry.activate parent)
      h.registered_sources htracked
    intro n hn
    exact (inheritedGeometry_tile_mem_iff state parent hparent row theta (by linarith) (by linarith) n).mpr (Or.inl hn)
  · exact Registry.registerGeometry_jobsOnly h.jobs_only after state.cursor
  · exact Registry.registerGeometry_allValid (Registry.activate_allValid h.valid_records parent)
      after state.cursor hgeometry hscale
  · exact Registry.inherited_transaction_waitingCorrespondence h.waiting h.registered_sources h.source_tracked
      parent row _ _ _ theta (by linarith) (by linarith) hunused state.cursor
  · exact Registry.registerGeometry_pending (Registry.activate_pending h.pending parent) state.cursor hdeadline
  · exact Registry.registerGeometry_respectsLabels (Registry.activate_respectsLabels h.labels_respected parent)
      after state.cursor

end State

end

end TailPacking.Physical
