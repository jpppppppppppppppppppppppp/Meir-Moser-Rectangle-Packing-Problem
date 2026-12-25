import ProofFormalization.PhysicalState

/-! The main-row branch of the actual physical state transition. -/

namespace TailPacking.Physical.State

open Set PackingState Scheduling

noncomputable section

def mainGeometry (state : Physical.State) (row : RowOperation.PrescribedRow)
    (hfit : row.H ≤ (state.geometry.rectangles .primary).longSide)
    (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) : PackingState.State :=
  MainRowOperation.startAndSplit state.geometry state.registry.registered row
    (state.geometry.rectangles .primary).longSide hfit
    (state.geometry.rectangles .primary).x (state.geometry.rectangles .primary).y
    (state.geometry.rectangles .primary).shortOrientation theta ht₀ ht₁

def commitMain (state : Physical.State) (row : RowOperation.PrescribedRow)
    (hfit : row.H ≤ (state.geometry.rectangles .primary).longSide)
    (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) (nextMain : ℕ) : Physical.State :=
  { state with
    geometry := state.mainGeometry row hfit theta ht₀ ht₁
    registry := state.registry.registerGeometry (state.mainGeometry row hfit theta ht₀ ht₁) state.cursor
    mainReserved := state.mainReserved ∪ rowMembers row
    nextMain := nextMain }

theorem mainGeometry_tile_mem_iff (state : Physical.State) (row : RowOperation.PrescribedRow)
    (hfit : row.H ≤ (state.geometry.rectangles .primary).longSide)
    (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) (n : ℕ) :
    PieceId.tile n ∈ (state.mainGeometry row hfit theta ht₀ ht₁).active ↔
      PieceId.tile n ∈ state.geometry.active ∨ n ∈ rowMembers row := by
  rw [mainGeometry, MainRowOperation.startAndSplit_tile_mem_iff, mem_rowMembers]

theorem commitMain_core {m : ℕ} {state : Physical.State} (h : state.Core m)
    (hprimary : PieceId.primary ∈ state.geometry.active)
    (row : RowOperation.PrescribedRow)
    (hwidth : row.W = (state.geometry.rectangles .primary).shortSide)
    (hfit : row.H ≤ (state.geometry.rectangles .primary).longSide)
    (hbefore : ∀ i ∈ state.mainReserved, i < state.cursor)
    (hfuture : ∀ j < row.demand, state.cursor ≤ row.indices j)
    (hmain : ∀ j < row.demand, state.labels (row.indices j) = .main)
    (theta : ℝ) (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ))
    (hsmall : row.H ≤ 1) (hindices : ∀ j < row.demand, 16 ≤ row.indices j)
    (hadmissible : ∀ j < row.demand, row.indices j ∈ Windows.admissible row.H)
    (hreserve : (1 / 8 : ℝ) * row.H ^ (5 / 4 : ℝ) ≤ row.endpoint)
    (hendpoint : row.endpoint ≤ (1 + Geometry.eta) * row.H)
    (hscale : ∀ key ∈ state.registry.newGeometryKeys
        (state.mainGeometry row hfit theta (by linarith) (by linarith)),
      InheritedRows.InheritedScale
        ((state.mainGeometry row hfit theta (by linarith) (by linarith)).rectangles key).shortSide)
    (hdeadline : ∀ key ∈ state.registry.newGeometryKeys
        (state.mainGeometry row hfit theta (by linarith) (by linarith)),
      state.cursor ≤ Jobs.windowFirst
        ((state.mainGeometry row hfit theta (by linarith) (by linarith)).rectangles key).shortSide)
    (nextMain : ℕ) :
    (state.commitMain row hfit theta (by linarith) (by linarith) nextMain).Core m := by
  let after := state.mainGeometry row hfit theta (by linarith) (by linarith)
  have hunused : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ state.geometry.active := by
    intro j hj
    exact Registry.future_main_tiles_fresh h.labels_respected h.materialized_sources hbefore
      (hfuture j hj) (hmain j hj)
  have hpartition : after.Valid (tailSide m) :=
    MainRowOperation.startAndSplit_valid h.partition h.source_tracked state.registry.registered hprimary row
      _ hfit _ _ _ theta (by linarith) (by linarith)
      ((state.geometry.rectangles .primary).primary_parent_geometry row hwidth) hunused
  have htracked : after.SourceTracked := MainRowOperation.startAndSplit_sourceTracked h.source_tracked
    state.registry.registered row _ hfit _ _ _ theta (by linarith) (by linarith)
  have hgeometry : after.JobGeometry := MainRowOperation.startAndSplit_jobGeometry h.job_geometry
    state.registry.registered row _ hfit _ _ _ theta htLower htUpper hsmall hindices hadmissible hreserve hendpoint
  have hmaterialized := Registry.main_transaction_materialized h.materialized_sources h.materialized_complete
    row _ hfit (state.geometry.rectangles .primary).x (state.geometry.rectangles .primary).y
    (state.geometry.rectangles .primary).shortOrientation theta (by linarith) (by linarith) state.cursor
  refine ⟨h.cursor_lower, hpartition, ?_, ?_, htracked, hgeometry, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hmaterialized.1, hmaterialized.2⟩
  · intro i hi hlt
    exact (mainGeometry_tile_mem_iff state row hfit theta (by linarith) (by linarith) i).mpr
      (Or.inl (h.placed_prefix i hi hlt))
  · intro i hi
    rcases (mainGeometry_tile_mem_iff state row hfit theta (by linarith) (by linarith) i).mp hi with hold | hnew
    · exact h.no_earlier i hold
    · obtain ⟨j, rfl⟩ := (mem_rowMembers row i).mp hnew
      exact h.cursor_lower.trans (hfuture j j.isLt)
  · apply Registry.registerGeometry_sourceTracked h.registered_sources htracked
    intro n hn
    exact (mainGeometry_tile_mem_iff state row hfit theta (by linarith) (by linarith) n).mpr (Or.inl hn)
  · exact Registry.registerGeometry_jobsOnly h.jobs_only after state.cursor
  · exact Registry.registerGeometry_allValid h.valid_records after state.cursor hgeometry hscale
  · exact Registry.main_transaction_waitingCorrespondence h.waiting h.registered_sources h.source_tracked
      row _ hfit _ _ _ theta (by linarith) (by linarith) hunused state.cursor
  · exact Registry.registerGeometry_pending h.pending state.cursor hdeadline
  · exact Registry.registerGeometry_respectsLabels h.labels_respected after state.cursor
  · intro i hi
    rcases Finset.mem_union.mp hi with hold | hnew
    · exact h.main_labels i hold
    · obtain ⟨j, rfl⟩ := (mem_rowMembers row i).mp hnew
      exact hmain j j.isLt

end

end TailPacking.Physical.State
