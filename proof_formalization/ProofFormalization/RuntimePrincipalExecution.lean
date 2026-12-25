import ProofFormalization.RuntimePrincipalLedger
import ProofFormalization.RuntimeGeometry

namespace TailPacking.PrincipalLedger

open Set PackingState Scheduling
noncomputable section
set_option maxHeartbeats 800000
attribute [local instance] Classical.propDecidable

/-- The same genuine RowReady interface used by the geometric program extends
the stronger principal ledger trace at its actual endpoint-split command. -/
theorem Trace.finish_ready {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State} {entries : List Entry}
    (trace : Trace m runtime.physical entries) (core : runtime.physical.Core m)
    (hN : AutomaticJobCreation.threshold ≤ runtime.physical.cursor)
    (row : RowOperation.PrescribedRow) (hrow : runtime.row = some row)
    (ready : RuntimeGeometry.RowReady m a runtime row) (mark : ℝ) :
    Trace m (ConstructionRuntime.finishSplit runtime mark).physical
      (rowEntry row runtime.parent :: entries) := by
  have hn16 := AutomaticJobCreation.threshold_large.trans hN
  have ht := ConstructionRuntime.splitMark_bounds mark
  cases ready with
  | inherited key hparent hjob hactive indices hassigned hchecked =>
      have hd := CheckedRows.checkRow_some_data _ _ _ row hchecked
      have ha : (runtime.physical.registry.records key).assignment = some (rowMembers row) := by
        rw [hd.2.2.2.2.2]
        exact hassigned
      have hp := AutomaticJobCreation.assigned_row_properties core key hjob hactive row ha hd.2.2.1
      have hfresh := PhysicalBudgets.inherited_indices_fresh core key hjob hactive row ha
      rw [RuntimeGeometry.finishSplit_inherited runtime row hrow key hparent mark, hparent]
      exact trace.inherited core key hjob row hfresh
        (fun j hj => hn16.trans (hp.1 j hj)) hp.2 _ (by linarith) (by linarith)
  | main hparent hprimary batch U hUlower hUupper hfit hbefore hagrees hnext =>
      have hfitRow : row.H ≤ (runtime.physical.geometry.rectangles .primary).longSide :=
        hagrees.height.trans_le hfit
      have hmemb : ∀ j < row.demand, row.indices j ∈ batch.members := by
        intro j hj
        rw [hagrees.indices j hj]
        apply Finset.mem_image.mpr
        refine ⟨j, Finset.mem_range.mpr ?_, rfl⟩
        have hd := hagrees.demand
        change row.demand = batch.selection.count at hd
        omega
      have hfuture : ∀ j < row.demand, runtime.physical.cursor ≤ row.indices j := by
        intro j hj
        exact_mod_cast (batch.member_bounds (hmemb j hj)).1
      have hfresh : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ runtime.physical.geometry.active := by
        intro j hj
        exact Registry.future_main_tiles_fresh core.labels_respected core.materialized_sources
          hbefore (hfuture j hj) (batch.member_bounds (hmemb j hj)).2.1
      have heligible : ∀ j < row.demand, row.indices j ∈ Windows.admissible row.H := by
        intro j hj
        rw [hagrees.height]
        exact batch.marked_members_admissible hUlower hUupper _ (hmemb j hj)
      rw [RuntimeGeometry.finishSplit_main runtime row hrow hparent hfitRow mark, hparent]
      exact trace.main core row hfitRow hfresh (fun j hj => hn16.trans (hfuture j hj)) heligible
        _ (by linarith) (by linarith) runtime.selectedNext

/-- All other program phases retain the geometry and the set of registered keys.
Allocation may change assignment metadata, already covered by the persistence theorem. -/
theorem nonSplit_bookkeeping (m horizon : ℕ) (runtime : ConstructionRuntime.State)
    (reply : QueryMachine.Reply) (hne : runtime.phase ≠ .split) :
    (ConstructionRuntime.step m horizon runtime reply).physical.geometry = runtime.physical.geometry ∧
      (ConstructionRuntime.step m horizon runtime reply).physical.registry.registered = runtime.physical.registry.registered := by
  cases hphase : runtime.phase <;> simp only [ConstructionRuntime.step, hphase]
  all_goals try simp only [ConstructionRuntime.finishQuotas, ConstructionRuntime.cacheBad,
    ConstructionRuntime.finishPermutation, ConstructionRuntime.checkLoads, ConstructionRuntime.checkAllocation,
    ConstructionRuntime.chooseMain, ConstructionRuntime.chooseInherited, ConstructionRuntime.selectRow,
    ConstructionRuntime.finishHeight, ConstructionRuntime.prepareSplit, ConstructionRuntime.prepareQuota,
    ConstructionRuntime.fail]
  all_goals repeat' split
  all_goals try exact False.elim (hne hphase)
  all_goals first | exact ⟨rfl, rfl⟩ | trivial

/-- A real runtime step extends the ledger using only the already required geometric
Core and readiness of the actual stored row, not a ledger-load hypothesis. -/
theorem Trace.step {m : ℕ} {a : ℝ} (horizon : ℕ) {runtime : ConstructionRuntime.State} {entries : List Entry}
    (trace : Trace m runtime.physical entries) (core : runtime.physical.Core m)
    (hN : AutomaticJobCreation.threshold ≤ runtime.physical.cursor)
    (hready : runtime.phase = .split → ∀ row, runtime.row = some row → RuntimeGeometry.RowReady m a runtime row)
    (reply : QueryMachine.Reply) :
    ∃ afterEntries, Trace m (ConstructionRuntime.step m horizon runtime reply).physical afterEntries := by
  by_cases hs : runtime.phase = .split
  · rw [ConstructionRuntime.step, hs]
    cases hrow : runtime.row with
    | none =>
        exact ⟨entries, trace.bookkeeping _ (by simp [ConstructionRuntime.finishSplit, hrow, ConstructionRuntime.fail])
          (by simp [ConstructionRuntime.finishSplit, hrow, ConstructionRuntime.fail])
          (by simpa [ConstructionRuntime.finishSplit, hrow, ConstructionRuntime.fail] using Registry.Persists.refl runtime.physical.registry)⟩
    | some row => exact ⟨_, trace.finish_ready core hN row hrow (hready hs row hrow) (reply.getD 0)⟩
  · have hb := nonSplit_bookkeeping m horizon runtime reply hs
    exact ⟨entries, trace.bookkeeping _ hb.1 hb.2 (ConstructionRuntime.step_registry_persists m horizon runtime reply)⟩

/-- Finite actual query prefixes have exact principal ledgers once the real
geometric induction supplies its Core and stored-row readiness conditions. -/
theorem run_has_ledgerTrace {m : ℕ} {a : ℝ} (horizon time : ℕ) (sample : AdaptiveQueries.Sample)
    (hcore : ∀ j < time, (ConstructionRuntime.run m horizon j sample).physical.Core m)
    (hlarge : AutomaticJobCreation.threshold ≤ m)
    (hready : ∀ j < time, (ConstructionRuntime.run m horizon j sample).phase = .split → ∀ row,
      (ConstructionRuntime.run m horizon j sample).row = some row →
      RuntimeGeometry.RowReady m a (ConstructionRuntime.run m horizon j sample) row) :
    ∃ entries, Trace m (ConstructionRuntime.run m horizon time sample).physical entries := by
  induction time with
  | zero => exact ⟨[], .initial⟩
  | succ time ih =>
      obtain ⟨entries, htrace⟩ := ih (fun j hj => hcore j (by omega)) (fun j hj => hready j (by omega))
      have hN := hlarge.trans (ConstructionRuntime.run_cursor_bounds m horizon time sample).1
      have hs := htrace.step horizon (hcore time (by omega)) hN (hready time (by omega))
        (QueryMachine.actualReply (QueryMachine.stateDecision (ConstructionRuntime.initial m)
          ConstructionRuntime.command (ConstructionRuntime.step m horizon)) time sample)
      simpa only [ConstructionRuntime.run, QueryMachine.machineState_succ] using hs

/-- Direct statement for the actual run: one common row ledger works for every
target index N, and principal registration is exactly materialization of its source tile. -/
theorem run_principalLoad_decomposition {m : ℕ} {a : ℝ} (horizon time : ℕ)
    (sample : AdaptiveQueries.Sample)
    (hcore : ∀ j < time, (ConstructionRuntime.run m horizon j sample).physical.Core m)
    (hlarge : AutomaticJobCreation.threshold ≤ m)
    (hready : ∀ j < time, (ConstructionRuntime.run m horizon j sample).phase = .split → ∀ row,
      (ConstructionRuntime.run m horizon j sample).row = some row →
      RuntimeGeometry.RowReady m a (ConstructionRuntime.run m horizon j sample) row) :
    ∃ entries, Trace m (ConstructionRuntime.run m horizon time sample).physical entries ∧
      SourcesExact (ConstructionRuntime.run m horizon time sample).physical ∧
      ∀ N : ℕ, (ConstructionRuntime.run m horizon time sample).physical.registry.principalLoad N =
        inheritedEntriesLoad entries N + mainEntriesLoad entries N := by
  obtain ⟨entries, htrace⟩ := run_has_ledgerTrace horizon time sample hcore hlarge hready
  exact ⟨entries, htrace, htrace.sourcesExact, htrace.principalLoad_split⟩

end
end TailPacking.PrincipalLedger
