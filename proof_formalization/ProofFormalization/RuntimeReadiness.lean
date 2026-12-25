import ProofFormalization.MainBootstrap
import ProofFormalization.RuntimeDeadlines
import ProofFormalization.RuntimeMetadata

/-! Phase-specific witnesses for the rows selected by the actual program. -/

namespace TailPacking.RuntimeGeometry

open PackingState Scheduling ConstructionRuntime MainRows

noncomputable section

def MainChosen (m : ℕ) (a : ℝ) (runtime : ConstructionRuntime.State) : Prop :=
  runtime.parent = none ∧ ∃ batch : MainRowBatch
    {i | runtime.physical.labels i = .main} m runtime.physical.cursor a
      (runtime.physical.geometry.rectangles .primary).shortSide,
    runtime.selected = batch.members ∧
    runtime.selectedNext = batch.indices batch.selection.count ∧
    ∀ i ∈ runtime.physical.mainReserved, i < runtime.physical.cursor

structure Readiness (m : ℕ) (a : ℝ) (runtime : ConstructionRuntime.State) : Prop where
  height : runtime.phase = .height → MainChosen m a runtime
  cut : runtime.phase = .prepareSplit ∨ runtime.phase = .split →
    ∃ row, runtime.row = some row ∧ RowReady m a runtime row

theorem readiness_of_other_phase {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (hheight : runtime.phase ≠ .height) (hprepare : runtime.phase ≠ .prepareSplit)
    (hsplit : runtime.phase ≠ .split) : Readiness m a runtime := by
  exact ⟨fun h => (hheight h).elim, fun h => (h.elim hprepare hsplit).elim⟩

theorem initial_readiness (m : ℕ) (a : ℝ) : Readiness m a (initial m) := by
  apply readiness_of_other_phase <;> simp [initial]

theorem RowReady.transport {m : ℕ} {a : ℝ} {before after : ConstructionRuntime.State}
    {row : RowOperation.PrescribedRow} (ready : RowReady m a before row)
    (hphysical : after.physical = before.physical) (hparent : after.parent = before.parent)
    (hnext : after.selectedNext = before.selectedNext) : RowReady m a after row := by
  rcases before with ⟨bp, bphase, bcached, bbad, bsnap, bcurrent, bpool,
    bqueue, bmarks, baq, bselected, bnext, brow, bparent, bcut, bboundary⟩
  rcases after with ⟨ap, aphase, acached, abad, asnap, acurrent, apool,
    aqueue, amarks, aaq, aselected, anext, arow, aparent, acut, aboundary⟩
  dsimp only at hphysical hparent hnext
  subst ap aparent anext
  cases ready with
  | inherited key hp hj ha indices hi hc => exact .inherited key hp hj ha indices hi hc
  | main hp hprimary batch U hl hu hf hb he hn =>
    exact .main hp hprimary batch U hl hu hf hb he hn

theorem chooseMain_readiness {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (hm : 1 ≤ m)
    (batch : MainRowBatch {i | runtime.physical.labels i = .main} m runtime.physical.cursor a
      (runtime.physical.geometry.rectangles .primary).shortSide)
    (hbefore : ∀ i ∈ runtime.physical.mainReserved, i < runtime.physical.cursor) :
    Readiness m a (chooseMain m runtime) := by
  classical
  cases hbins : requiredBinFailure runtime {batch.bin, batch.bin + 1} with
  | none =>
    rw [(certificate.chooseMain_selection hm batch hbins).1]
    refine ⟨fun _ => ⟨rfl, batch, rfl, rfl, hbefore⟩, ?_⟩
    simp
  | some reason =>
    have hbin := MainSelectionMeasurability.containingBin_unique hm batch.bin_start batch.bin_end
    have heq : chooseMain m runtime = fail runtime reason := by simp only [chooseMain, hbin, hbins]
    rw [heq]
    apply readiness_of_other_phase <;> simp [fail]

theorem chooseInherited_readiness {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (hN : AutomaticJobCreation.threshold ≤ runtime.physical.cursor)
    (key : PieceId) (hjob : key.IsJob) (hactive : key ∈ runtime.physical.geometry.active)
    (indices : Finset ℕ) (hassigned : (runtime.physical.registry.records key).assignment = some indices) :
    Readiness m a (chooseInherited runtime key) := by
  obtain ⟨row, hrow, hphase, _, hready⟩ := certificate.chooseInherited_ready hN key hjob hactive indices hassigned
  refine ⟨?_, fun _ => ⟨row, hrow, hready⟩⟩
  intro h
  rw [hphase] at h
  cases h

/-- The inherited branch uses the actual label, completed literal assignment,
and deadline invariant to recover its live parent. -/
theorem selectRow_readiness {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (frame : GeometricFrame m runtime.physical)
    (hm : 1 ≤ m) (hN : AutomaticJobCreation.threshold ≤ runtime.physical.cursor)
    (records : Records m runtime) (hstarted : runtime.physical.registry.StartedAssigned)
    (hdeadlines : runtime.physical.registry.DeadlinesChecked runtime.physical.cursor)
    (hbatch : runtime.physical.labels runtime.physical.cursor = .main →
      Nonempty (MainRowBatch {i | runtime.physical.labels i = .main} m runtime.physical.cursor a
        (runtime.physical.geometry.rectangles .primary).shortSide)) :
    Readiness m a (selectRow m runtime) := by
  classical
  unfold selectRow
  split
  · apply readiness_of_other_phase <;> simp
  · rename_i hunplaced
    cases hlabel : runtime.physical.labels runtime.physical.cursor with
    | unrevealed => apply readiness_of_other_phase <;> simp [fail]
    | main =>
      obtain ⟨batch⟩ := hbatch hlabel
      have hnext := Physical.State.unplaced_main_at_next certificate.core frame.frontier hunplaced hlabel
      exact chooseMain_readiness certificate hm batch (Physical.State.mainFrontier_no_reserved_at_cursor frame.frontier hnext)
    | inherited key =>
      obtain ⟨_, hjob, hactive, _, assigned, hassigned, _, _⟩ :=
        Physical.State.unplaced_inherited_selects_waiting certificate.core records.sources records.canonical
          hstarted hdeadlines hunplaced key hlabel
      exact chooseInherited_readiness certificate hN key hjob hactive assigned hassigned

theorem finishHeight_readiness {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (hm : 1 ≤ m)
    (hprimary : PieceId.primary ∈ runtime.physical.geometry.active)
    (hchosen : MainChosen m a runtime) (mark : ℝ) :
    Readiness m a (finishHeight runtime mark) := by
  obtain ⟨hparent, batch, hselected, hnext, hbefore⟩ := hchosen
  obtain ⟨row, hrow, hphase, _, hready⟩ :=
    certificate.finishHeight_ready hm hparent hprimary batch hselected hnext hbefore mark
  refine ⟨?_, fun _ => ⟨row, hrow, hready⟩⟩
  intro h
  rw [hphase] at h
  cases h

theorem prepareSplit_readiness {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    {row : RowOperation.PrescribedRow} (hrow : runtime.row = some row) (ready : RowReady m a runtime row) :
    Readiness m a (prepareSplit runtime) := by
  classical
  simp only [prepareSplit, hrow]
  split_ifs
  · apply readiness_of_other_phase <;> simp [fail]
  · apply readiness_of_other_phase <;> simp [fail]
  · refine ⟨?_, fun _ => ⟨row, rfl, ready.transport rfl rfl rfl⟩⟩
    simp


theorem readiness_of_high_rank {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (hrank : 7 ≤ phaseRank runtime.phase) : Readiness m a runtime := by
  apply readiness_of_other_phase
  all_goals intro h; rw [h] at hrank; norm_num [phaseRank] at hrank

/-- Every actual control transition preserves readiness. The certificate and
frame premises will be supplied by the simultaneous geometric induction. -/
theorem step_readiness {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (frame : GeometricFrame m runtime.physical)
    (hm : 1 ≤ m) (hN : AutomaticJobCreation.threshold ≤ runtime.physical.cursor)
    (records : Records m runtime) (hstarted : runtime.physical.registry.StartedAssigned)
    (deadlines : DeadlineChecks runtime) (ready : Readiness m a runtime)
    (hbatch : runtime.physical.labels runtime.physical.cursor = .main →
      Nonempty (MainRowBatch {i | runtime.physical.labels i = .main} m runtime.physical.cursor a
        (runtime.physical.geometry.rectangles .primary).shortSide))
    (horizon : ℕ) (reply : QueryMachine.Reply) :
    Readiness m a (step m horizon runtime reply) := by
  classical
  cases hphase : runtime.phase <;> simp only [step, hphase]
  · split <;> apply readiness_of_other_phase <;> simp
  · cases hnext : RevealSchedule.nextDue m runtime.physical.cursor runtime.cached with
    | none => apply readiness_of_other_phase <;> simp
    | some bin => apply readiness_of_other_phase <;> simp [prepareQuota]
  · cases hqueue : runtime.quotaQueue with
    | nil =>
      simp only
      unfold finishQuotas
      split
      · apply readiness_of_other_phase <;> simp [cacheBad]
      · split_ifs <;> apply readiness_of_other_phase <;> simp [cacheBad]
    | cons key rest =>
      simp only
      apply readiness_of_other_phase <;> simp
  · unfold finishPermutation
    split <;> apply readiness_of_other_phase <;> simp [cacheBad]
  · unfold checkLoads
    split_ifs <;> apply readiness_of_other_phase <;> simp [fail]
  · cases hqueue : runtime.allocationQueue with
    | nil =>
      simp only
      apply readiness_of_other_phase <;> simp
    | cons key rest =>
      simp only
      unfold checkAllocation
      dsimp only
      split
      · apply readiness_of_other_phase <;> simp
      · split
        · apply readiness_of_other_phase <;> simp [fail]
        · split_ifs <;> apply readiness_of_other_phase <;> simp [fail]
  · exact selectRow_readiness certificate frame hm hN records hstarted
      (allDueAssigned_deadlinesChecked (deadlines.before_cut (Or.inl hphase))) hbatch
  · exact finishHeight_readiness certificate hm frame.primary_active (ready.height hphase) _
  · obtain ⟨row, hrow, hready⟩ := ready.cut (Or.inl hphase)
    exact prepareSplit_readiness hrow hready
  · exact readiness_of_high_rank (finishSplit_rank _ _)
  · split <;> apply readiness_of_other_phase <;> simp [fail]
  · exact ready
  · exact ready

end

end TailPacking.RuntimeGeometry
