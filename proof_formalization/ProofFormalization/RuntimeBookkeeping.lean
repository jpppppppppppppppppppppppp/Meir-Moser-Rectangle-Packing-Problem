import ProofFormalization.GeometricFrame
import ProofFormalization.RuntimeDeadlines

/-! Actual non-geometric runtime commands preserve the checked physical state. -/

namespace TailPacking.RuntimeGeometry

open PackingState Scheduling PhysicalBudgets

noncomputable section

/-- A proved physical bookkeeping update preserves the same actual forest
and exact counters. The new Core is checked separately for each real command. -/
def Certificate.bookkeeping {m : ℕ} {a : ℝ} {before after : ConstructionRuntime.State}
    (certificate : Certificate m a before) (core : after.physical.Core m)
    (hgeometry : after.physical.geometry = before.physical.geometry)
    (hretired : RetiredPreserved before.physical.registry after.physical.registry)
    (hcut : after.cutHeight = before.cutHeight)
    (hboundary : after.endpointBoundary = before.endpointBoundary) : Certificate m a after where
  data := certificate.data
  forest := certificate.forest
  core := core
  trace := .bookkeeping certificate.trace after.physical hgeometry hretired
  execution := hgeometry ▸ certificate.execution
  mapping := hgeometry ▸ certificate.mapping
  ordinary_eq := certificate.ordinary_eq
  cut_eq := hcut.trans certificate.cut_eq
  boundary_eq := hboundary.trans certificate.boundary_eq

theorem checkAllocation_core {m : ℕ} {runtime : ConstructionRuntime.State}
    (core : runtime.physical.Core m) (key : PieceId) (hkey : key ∈ runtime.physical.registry.registered)
    (hstarted : (runtime.physical.registry.records key).started = true →
      (runtime.physical.registry.records key).assignment.isSome) :
    (ConstructionRuntime.checkAllocation m runtime key).physical.Core m := by
  unfold ConstructionRuntime.checkAllocation
  dsimp only
  split
  · exact core
  · rename_i hnotReady
    have hnone : (runtime.physical.registry.records key).assignment = none := by
      cases hvalue : (runtime.physical.registry.records key).assignment with
      | none => rfl
      | some indices => exact False.elim (hnotReady (Or.inl (by simp [hvalue])))
    have hnotStarted : (runtime.physical.registry.records key).started = false := by
      cases hvalue : (runtime.physical.registry.records key).started with
      | false => rfl
      | true => have h := hstarted hvalue; simp [hnone] at h
    split
    · exact core
    · split
      · rename_i hcard
        exact Physical.State.commit_actualAssignment_core core key hkey hnotStarted hnone hcard
      · exact core

theorem Certificate.checkAllocation {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (key : PieceId) (hkey : key ∈ runtime.physical.registry.registered)
    (hstarted : (runtime.physical.registry.records key).started = true →
      (runtime.physical.registry.records key).assignment.isSome) :
    Nonempty (Certificate m a (ConstructionRuntime.checkAllocation m runtime key)) := by
  have hcore := checkAllocation_core certificate.core key hkey hstarted
  rcases ConstructionRuntime.checkAllocation_outcome m runtime key with ⟨heq, _⟩ | ⟨assigned, heq⟩ | ⟨reason, heq⟩
  · rw [heq]
    exact ⟨certificate⟩
  · rw [heq] at hcore ⊢
    exact ⟨certificate.bookkeeping hcore rfl (retired_assign runtime.physical.registry key assigned) rfl rfl⟩
  · rw [heq]
    exact ⟨certificate.transport rfl rfl rfl⟩

theorem finishPermutation_core {m : ℕ} (hm : 1 ≤ m) {runtime : ConstructionRuntime.State}
    (core : runtime.physical.Core m) (records : ConstructionRuntime.Records m runtime)
    (huncached : runtime.currentBin ∉ runtime.cached) (mark : ℝ)
    (hmain : ∀ i ∈ runtime.physical.mainReserved,
      (ConstructionRuntime.finishPermutation m runtime mark).physical.labels i = runtime.physical.labels i) :
    (ConstructionRuntime.finishPermutation m runtime mark).physical.Core m := by
  cases heval : BinRevelation.evaluate runtime.poolRegistry m runtime.currentBin runtime.quotaMarks
      (ConstructionRuntime.unitMark mark) with
  | none => simpa only [ConstructionRuntime.finishPermutation, heval, ConstructionRuntime.cacheBad] using core
  | some labels =>
      simp only [ConstructionRuntime.finishPermutation, heval] at hmain ⊢
      apply Physical.State.commitLabels_core core _ _ hmain
      intro key hkey assigned hassigned i hi
      have hcanonical := records.canonical key hkey assigned hassigned
      have hwindow : i ∈ Bins.retainedWindow m (runtime.physical.registry.records key).height := by
        rw [hcanonical] at hi
        exact (Finset.mem_filter.mp hi).1
      exact LabelLedger.reveal_eq_on_cached hm runtime.physical.labels runtime.cached runtime.currentBin huncached labels
        (records.covered key hkey assigned hassigned hwindow)

theorem Certificate.finishPermutation {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (hm : 1 ≤ m)
    (records : ConstructionRuntime.Records m runtime) (huncached : runtime.currentBin ∉ runtime.cached) (mark : ℝ)
    (hmain : ∀ i ∈ runtime.physical.mainReserved,
      (ConstructionRuntime.finishPermutation m runtime mark).physical.labels i = runtime.physical.labels i) :
    Nonempty (Certificate m a (ConstructionRuntime.finishPermutation m runtime mark)) := by
  have hcore := finishPermutation_core hm certificate.core records huncached mark hmain
  cases heval : BinRevelation.evaluate runtime.poolRegistry m runtime.currentBin runtime.quotaMarks
      (ConstructionRuntime.unitMark mark) with
  | none =>
      simp only [ConstructionRuntime.finishPermutation, heval]
      exact ⟨certificate.transport rfl rfl rfl⟩
  | some labels =>
      simp only [ConstructionRuntime.finishPermutation, heval] at hcore ⊢
      exact ⟨certificate.bookkeeping hcore rfl (fun _ hkey hstarted => ⟨hkey, hstarted⟩) rfl rfl⟩

theorem Certificate.advance {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime)
    (htile : PieceId.tile runtime.physical.cursor ∈ runtime.physical.geometry.active)
    (hdeadlines : runtime.physical.registry.DeadlinesChecked runtime.physical.cursor) :
    Nonempty (Certificate m a { runtime with physical := runtime.physical.advance, phase := .prepare }) := by
  exact ⟨certificate.bookkeeping (Physical.State.advance_core certificate.core htile hdeadlines)
    rfl (fun _ hkey hstarted => ⟨hkey, hstarted⟩) rfl rfl⟩

end

end TailPacking.RuntimeGeometry


namespace TailPacking.ConstructionRuntime

open PackingState Scheduling

noncomputable section

def AllocationQueueRegistered (runtime : State) : Prop :=
  ∀ key ∈ runtime.allocationQueue, key ∈ runtime.physical.registry.registered

theorem allocationQueueRegistered_initial (m : ℕ) : AllocationQueueRegistered (initial m) := by
  intro key hkey
  simp [initial] at hkey

theorem AllocationQueueRegistered.transfer {before after : State} (h : AllocationQueueRegistered before)
    (hregistered : before.physical.registry.registered ⊆ after.physical.registry.registered)
    (hqueue : after.allocationQueue ⊆ before.allocationQueue) : AllocationQueueRegistered after := by
  intro key hkey
  exact hregistered (h key (hqueue hkey))

theorem checkAllocation_queueRegistered (m : ℕ) (runtime : State) (h : AllocationQueueRegistered runtime)
    (key : PieceId) : AllocationQueueRegistered (checkAllocation m runtime key) := by
  rcases checkAllocation_outcome m runtime key with ⟨heq, _⟩ | ⟨assigned, heq⟩ | ⟨reason, heq⟩
  · rw [heq]
    exact h
  · rw [heq]
    exact h
  · rw [heq]
    exact h

theorem step_queueRegistered (m horizon : ℕ) (runtime : State) (reply : QueryMachine.Reply)
    (h : AllocationQueueRegistered runtime) : AllocationQueueRegistered (step m horizon runtime reply) := by
  have hpersist := step_registry_persists m horizon runtime reply
  cases hphase : runtime.phase <;> simp only [step, hphase] at hpersist ⊢
  case checkLoads =>
    unfold checkLoads
    split
    · exact h
    · split
      · exact h
      · intro key hkey
        exact Finset.mem_toList.mp hkey
  case allocations =>
    cases hqueue : runtime.allocationQueue with
    | nil =>
        intro key hkey
        cases hkey
    | cons key rest =>
        apply checkAllocation_queueRegistered
        intro other hother
        apply h other
        rw [hqueue]
        exact List.mem_cons_of_mem key hother
  all_goals apply h.transfer hpersist.1
  all_goals try simp only [finishQuotas, cacheBad, finishPermutation,
    chooseMain, chooseInherited, selectRow, finishHeight, prepareSplit, prepareQuota, fail, finishSplit]
  all_goals repeat' ((try dsimp only); split)
  all_goals exact List.Subset.refl _

theorem run_queueRegistered (m horizon time : ℕ) (sample : AdaptiveQueries.Sample) :
    AllocationQueueRegistered (run m horizon time sample) := by
  induction time with
  | zero => exact allocationQueueRegistered_initial m
  | succ time ih =>
      unfold run
      rw [QueryMachine.machineState_succ]
      exact step_queueRegistered m horizon _ _ ih

end

end TailPacking.ConstructionRuntime

namespace TailPacking.RuntimeGeometry

open PackingState Scheduling

noncomputable section

/-- All non-split commands preserve the actual geometric certificate.
The remaining control inputs state exactly the label protection, started-job
assignment, and advance-deadline facts supplied by the runtime metadata. -/
theorem Certificate.nonSplit_step {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (hm : 1 ≤ m)
    (records : ConstructionRuntime.Records m runtime)
    (hqueue : ConstructionRuntime.AllocationQueueRegistered runtime)
    (hstarted : ∀ key ∈ runtime.physical.registry.registered,
      (runtime.physical.registry.records key).started = true →
      (runtime.physical.registry.records key).assignment.isSome)
    (huncached : runtime.phase = .permutation → runtime.currentBin ∉ runtime.cached)
    (hmain : runtime.phase = .permutation → ∀ mark : ℝ, ∀ i ∈ runtime.physical.mainReserved,
      (ConstructionRuntime.finishPermutation m runtime mark).physical.labels i = runtime.physical.labels i)
    (hdeadlines : runtime.phase = .advance → runtime.physical.registry.DeadlinesChecked runtime.physical.cursor)
    (hnotSplit : runtime.phase ≠ .split) (horizon : ℕ) (reply : QueryMachine.Reply) :
    Nonempty (Certificate m a (ConstructionRuntime.step m horizon runtime reply)) := by
  cases hphase : runtime.phase <;> simp only [ConstructionRuntime.step, hphase]
  case split => exact False.elim (hnotSplit hphase)
  case permutation =>
    exact certificate.finishPermutation hm records (huncached hphase) _ (hmain hphase _)
  case allocations =>
    cases hlist : runtime.allocationQueue with
    | nil => exact ⟨certificate.transport rfl rfl rfl⟩
    | cons key rest =>
        let popped : ConstructionRuntime.State := { runtime with allocationQueue := rest }
        have poppedCertificate : Certificate m a popped := certificate.transport rfl rfl rfl
        have hkey : key ∈ runtime.physical.registry.registered := by
          apply hqueue key
          rw [hlist]
          exact List.mem_cons_self
        simpa only [popped, hphase] using poppedCertificate.checkAllocation key hkey (hstarted key hkey)
  case advance =>
    split
    · rename_i htile
      exact certificate.advance htile (hdeadlines hphase)
    · exact ⟨certificate.transport rfl rfl rfl⟩
  all_goals try simp only [ConstructionRuntime.finishQuotas, ConstructionRuntime.cacheBad,
    ConstructionRuntime.checkLoads, ConstructionRuntime.chooseMain, ConstructionRuntime.chooseInherited,
    ConstructionRuntime.selectRow, ConstructionRuntime.finishHeight, ConstructionRuntime.prepareSplit,
    ConstructionRuntime.prepareQuota, ConstructionRuntime.fail]
  all_goals repeat' split
  all_goals exact ⟨certificate.transport rfl rfl rfl⟩


/-- New jobs created by the real split have strictly future deadlines;
existing checked deadlines survive activation and persistent registration. -/
theorem Certificate.finish_deadlinesChecked {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (hm : 1 ≤ m)
    (hN : AutomaticJobCreation.threshold ≤ runtime.physical.cursor)
    (hdeadlines : runtime.physical.registry.DeadlinesChecked runtime.physical.cursor)
    (row : RowOperation.PrescribedRow) (hrow : runtime.row = some row)
    (ready : RowReady m a runtime row) (mark : ℝ) :
    (ConstructionRuntime.finishSplit runtime mark).physical.registry.DeadlinesChecked runtime.physical.cursor := by
  have ht := ConstructionRuntime.splitMark_bounds mark
  cases ready with
  | inherited key hparent hjob hactive indices hassigned hchecked =>
      let processed := AutomaticJobCreation.materializeAssignment certificate.core hN key hjob hactive indices hassigned
      have heq := checked_assignment_eq certificate.core hN key hjob hactive indices hassigned row hchecked
      have hnew := (AutomaticJobCreation.commitAllocated_automatic certificate.core hm hN key hjob hactive indices hassigned
        (ConstructionRuntime.splitMark mark) ht.1 ht.2).2
      rw [finishSplit_inherited runtime (.ofProcessed processed) (hrow.trans (congrArg some heq)) key hparent mark]
      exact Registry.registerGeometry_deadlinesChecked (Registry.activate_deadlinesChecked hdeadlines key)
        runtime.physical.cursor (fun key hkey => (hnew key hkey).2.2)
  | main hparent hprimary batch U hUlower hUupper hfit hbefore hagrees hnext =>
      have hfitRow := hagrees.height.trans_le hfit
      have hnew := (AutomaticJobCreation.commitMain_batch_automatic certificate.core hm hN hprimary batch hUlower hUupper
        le_rfl hfit hbefore (ConstructionRuntime.splitMark mark) ht.1 ht.2).2
      rw [finishSplit_main runtime row hrow hparent hfitRow mark]
      change (runtime.physical.commitMain row hfitRow (ConstructionRuntime.splitMark mark) _ _ runtime.selectedNext).registry.DeadlinesChecked _
      rw [Physical.State.commitMain_eq_of_prefix runtime.physical hagrees hfitRow hfit _ _ _, hnext]
      exact Registry.registerGeometry_deadlinesChecked hdeadlines runtime.physical.cursor
        (fun key hkey => (hnew key hkey).2.2)

theorem RowReady.finish_cursor_and_tile {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    {row : RowOperation.PrescribedRow} (ready : RowReady m a runtime row)
    (hrow : runtime.row = some row) (hcurrent : runtime.physical.cursor ∈ rowMembers row) (mark : ℝ) :
    (ConstructionRuntime.finishSplit runtime mark).physical.cursor = runtime.physical.cursor ∧
      PieceId.tile runtime.physical.cursor ∈ (ConstructionRuntime.finishSplit runtime mark).physical.geometry.active := by
  have ht := ConstructionRuntime.splitMark_bounds mark
  cases ready with
  | inherited key hparent hjob hactive indices hassigned hchecked =>
      rw [finishSplit_inherited runtime row hrow key hparent mark]
      refine ⟨rfl, ?_⟩
      exact (Physical.State.inheritedGeometry_tile_mem_iff runtime.physical key hjob row
        (ConstructionRuntime.splitMark mark) (by linarith) (by linarith) runtime.physical.cursor).mpr (Or.inr hcurrent)
  | main hparent hprimary batch U hUlower hUupper hfit hbefore hagrees hnext =>
      have hfitRow := hagrees.height.trans_le hfit
      rw [finishSplit_main runtime row hrow hparent hfitRow mark]
      refine ⟨rfl, ?_⟩
      apply (MainRowOperation.startAndSplit_tile_mem_iff runtime.physical.geometry runtime.physical.registry.registered row
        (runtime.physical.geometry.rectangles .primary).longSide hfitRow
        (runtime.physical.geometry.rectangles .primary).x (runtime.physical.geometry.rectangles .primary).y
        (runtime.physical.geometry.rectangles .primary).shortOrientation
        (ConstructionRuntime.splitMark mark) (by linarith) (by linarith) runtime.physical.cursor).mpr
      exact Or.inr ((mem_rowMembers row runtime.physical.cursor).mp hcurrent)

/-- The advance immediately following a genuine row execution succeeds:
the current tile was just materialized and every new deadline is future. -/
theorem Certificate.finish_then_advance {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (hm : 1 ≤ m) (ha : 0 < a)
    (hN : AutomaticJobCreation.threshold ≤ runtime.physical.cursor)
    (hdeadlines : runtime.physical.registry.DeadlinesChecked runtime.physical.cursor)
    (row : RowOperation.PrescribedRow) (hrow : runtime.row = some row)
    (ready : RowReady m a runtime row) (hcurrent : runtime.physical.cursor ∈ rowMembers row)
    (mark : ℝ) (horizon : ℕ) (reply : QueryMachine.Reply) :
    let after := ConstructionRuntime.step m horizon (ConstructionRuntime.finishSplit runtime mark) reply
    after.phase = .prepare ∧ Nonempty (Certificate m a after) := by
  obtain ⟨afterCertificate⟩ := certificate.finish_ready hm ha hN row hrow ready mark
  have hdead := certificate.finish_deadlinesChecked hm hN hdeadlines row hrow ready mark
  have hcursor := ready.finish_cursor_and_tile hrow hcurrent mark
  have htile : PieceId.tile (ConstructionRuntime.finishSplit runtime mark).physical.cursor ∈
      (ConstructionRuntime.finishSplit runtime mark).physical.geometry.active := hcursor.1.symm ▸ hcursor.2
  have hdeadline : (ConstructionRuntime.finishSplit runtime mark).physical.registry.DeadlinesChecked
      (ConstructionRuntime.finishSplit runtime mark).physical.cursor := hcursor.1.symm ▸ hdead
  dsimp only
  rw [ConstructionRuntime.step, (ready.finish_values hrow mark).1, if_pos htile]
  exact ⟨rfl, afterCertificate.advance htile hdeadline⟩

end

end TailPacking.RuntimeGeometry
