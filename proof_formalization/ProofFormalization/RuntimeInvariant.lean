import ProofFormalization.RuntimeRetained
import ProofFormalization.RuntimeReservations
import ProofFormalization.RuntimeEmptyPool

/-! Simultaneous geometric induction for the actual total construction runtime. -/

namespace TailPacking.RuntimeGeometry

open PackingState Scheduling ConstructionRuntime

noncomputable section

theorem frontier_labels_eq {m : ℕ} (hm : 1 ≤ m) {runtime : ConstructionRuntime.State}
    (cache : InitialOrCachedFrontier m runtime) (records : Records m runtime)
    (work : BinWork m runtime) (regular : RegularLabels m runtime)
    (huncached : runtime.currentBin ∉ runtime.cached) (hphase : runtime.phase = .permutation) (mark : ℝ) :
    ∀ i, m ≤ i → i ≤ runtime.physical.nextMain →
      (finishPermutation m runtime mark).physical.labels i = runtime.physical.labels i := by
  rcases cache with ⟨hempty, _⟩ | hcached
  · intro i _ _
    exact congrFun (finishPermutation_empty_registry_labels_eq hempty work hphase records.sources regular.2 mark) i
  · cases heval : BinRevelation.evaluate runtime.poolRegistry m runtime.currentBin runtime.quotaMarks (unitMark mark) with
    | none => intro i _ _; simp only [finishPermutation, heval, cacheBad]
    | some labels =>
        intro i hi hnext
        simp only [finishPermutation, heval]
        exact LabelLedger.reveal_eq_on_cached hm runtime.physical.labels runtime.cached runtime.currentBin huncached labels
          (hcached i hi hnext)

theorem nonSplit_mainFrontier {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (frontier : runtime.physical.MainFrontier m)
    (hlabels : runtime.phase = .permutation → ∀ mark : ℝ, ∀ i, m ≤ i → i ≤ runtime.physical.nextMain →
      (finishPermutation m runtime mark).physical.labels i = runtime.physical.labels i)
    (hnot : runtime.phase ≠ .split) (horizon : ℕ) (reply : QueryMachine.Reply) :
    (ConstructionRuntime.step m horizon runtime reply).physical.MainFrontier m := by
  cases hphase : runtime.phase <;> simp only [step, hphase]
  case split => exact False.elim (hnot hphase)
  case permutation =>
    have hl := hlabels hphase (reply.getD 0)
    cases heval : BinRevelation.evaluate runtime.poolRegistry m runtime.currentBin runtime.quotaMarks (unitMark (reply.getD 0)) with
    | none => simpa only [finishPermutation, heval, cacheBad] using frontier
    | some labels =>
        simp only [finishPermutation, heval] at hl ⊢
        exact Physical.State.commitLabels_mainFrontier frontier _
          (hl _ (certificate.core.cursor_lower.trans frontier.cursor_le_next) le_rfl)
          (fun i hi hlt => hl i hi hlt.le)
  case advance =>
    split
    · rename_i htile
      exact Physical.State.advance_mainFrontier certificate.core frontier htile
    · exact frontier
  all_goals try simp only [finishQuotas, cacheBad, checkLoads, checkAllocation, chooseMain,
    chooseInherited, selectRow, finishHeight, prepareSplit, prepareQuota, fail]
  all_goals repeat' split
  all_goals exact ⟨frontier.cursor_le_next, frontier.next_label, frontier.reserved_before, frontier.earlier_main_reserved⟩

theorem nonSplit_frame {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (frame : GeometricFrame m runtime.physical)
    (hlabels : runtime.phase = .permutation → ∀ mark : ℝ, ∀ i, m ≤ i → i ≤ runtime.physical.nextMain →
      (finishPermutation m runtime mark).physical.labels i = runtime.physical.labels i)
    (hnot : runtime.phase ≠ .split) (horizon : ℕ) (reply : QueryMachine.Reply) :
    GeometricFrame m (ConstructionRuntime.step m horizon runtime reply).physical := by
  have hg := nonSplit_step_geometry_cursor m horizon runtime reply hnot
  exact frame.transport hg.1 hg.2 (nonSplit_mainFrontier certificate frame.frontier hlabels hnot horizon reply)
    (nonSplit_step_creationEarly m horizon runtime reply frame.creation_early hnot)

structure Invariant (m : ℕ) (a : ℝ) (runtime : ConstructionRuntime.State) where
  certificate : Certificate m a runtime
  frame : GeometricFrame m runtime.physical
  readiness : Readiness m a runtime
  current : CutCurrent runtime
  advance : AdvanceReady runtime
  chosen_cache : ChosenCache m runtime
  frontier_cache : InitialOrCachedFrontier m runtime
  retained : runtime.physical.registry.RetainedNonempty m

def initial_invariant (m : ℕ) (hm : 1 ≤ m) (a : ℝ) : Invariant m a (initial m) :=
  ⟨initial_certificate m a, initial_frame m hm, initial_readiness m a,
    initial_cutCurrent m, initial_advanceReady m, initial_chosenCache m, initial_frontierCache m, Registry.retainedNonempty_empty m⟩

/-- Every actual program step preserves the simultaneous invariant. The
metadata inputs in this local lemma already have unconditional run theorems. -/
theorem Invariant.step {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (invariant : Invariant m a runtime) (hm : 1 ≤ m) (ha : 0 < a)
    (hN : AutomaticJobCreation.threshold ≤ runtime.physical.cursor)
    (hlarge : 12 ≤ a * Real.sqrt (runtime.physical.cursor : ℝ))
    (records : Records m runtime) (started : runtime.physical.registry.StartedAssigned)
    (deadlines : DeadlineChecks runtime) (regular : RegularLabels m runtime)
    (work : BinWork m runtime) (uncached : UncachedBin runtime)
    (mainCached : MainReservedCached m runtime) (queue : AllocationQueueRegistered runtime)
    (hbatch : runtime.physical.labels runtime.physical.cursor = .main →
      Nonempty (MainRows.MainRowBatch {i | runtime.physical.labels i = .main} m runtime.physical.cursor a
        (runtime.physical.geometry.rectangles .primary).shortSide))
    (horizon : ℕ) (reply : QueryMachine.Reply) : Nonempty (Invariant m a (ConstructionRuntime.step m horizon runtime reply)) := by
  have hcertFrame : Nonempty (Certificate m a (ConstructionRuntime.step m horizon runtime reply)) ∧
      GeometricFrame m (ConstructionRuntime.step m horizon runtime reply).physical := by
    by_cases hsplit : runtime.phase = .split
    · obtain ⟨row, hrow, ready⟩ := invariant.readiness.cut (Or.inr hsplit)
      have hcurrent := invariant.current (Or.inr hsplit) row hrow
      simp only [ConstructionRuntime.step, hsplit]
      exact ⟨invariant.certificate.finish_ready hm ha hN row hrow ready _,
        invariant.certificate.finish_frame hm hN invariant.frame hlarge row hrow ready hcurrent _⟩
    · have hstarted : ∀ key ∈ runtime.physical.registry.registered,
          (runtime.physical.registry.records key).started = true →
          (runtime.physical.registry.records key).assignment.isSome := by
        intro key hkey hstarted
        obtain ⟨indices, hassigned⟩ := started key hkey hstarted
        simp [hassigned]
      have hprefix := fun hp mark => frontier_labels_eq hm invariant.frontier_cache records work regular
        (uncached (Or.inr hp)) hp mark
      exact ⟨invariant.certificate.nonSplit_step hm records queue hstarted
        (fun hp => uncached (Or.inr hp))
        (fun hp mark => finishPermutation_mainLabels_eq hm mainCached (uncached (Or.inr hp)) mark)
        (fun hp => (invariant.advance hp).2) hsplit horizon reply,
        nonSplit_frame invariant.certificate invariant.frame hprefix hsplit horizon reply⟩
  obtain ⟨certificate⟩ := hcertFrame.1
  refine ⟨⟨certificate, hcertFrame.2,
    step_readiness invariant.certificate invariant.frame hm hN records started deadlines invariant.readiness hbatch horizon reply,
    step_cutCurrent invariant.certificate invariant.frame hm records started deadlines invariant.readiness invariant.current horizon reply,
    step_advanceReady invariant.certificate hm hN deadlines invariant.readiness invariant.current invariant.advance horizon reply,
    step_chosenCache invariant.certificate hm invariant.chosen_cache hbatch horizon reply, ?_, ?_⟩⟩
  · by_cases hsplit : runtime.phase = .split
    · obtain ⟨row, hrow, ready⟩ := invariant.readiness.cut (Or.inr hsplit)
      simp only [ConstructionRuntime.step, hsplit]
      exact invariant.certificate.finish_frontierCache invariant.frame invariant.frontier_cache invariant.chosen_cache
        hsplit row hrow ready _
    · exact nonSplit_frontierCache invariant.frontier_cache hsplit horizon reply
  · by_cases hsplit : runtime.phase = .split
    · obtain ⟨row, hrow, ready⟩ := invariant.readiness.cut (Or.inr hsplit)
      simp only [ConstructionRuntime.step, hsplit]
      exact invariant.certificate.finish_retainedNonempty hm hN invariant.retained row hrow ready _
    · exact nonSplit_retainedNonempty invariant.retained hsplit horizon reply

/-- All geometric and phase invariants hold along the actual total finite
horizon program, for every sample, once the original starting index is large.
No successful-run, ready-row, or budget hypothesis is left in this theorem. -/
theorem eventually_run_invariant (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ horizon time sample,
      Nonempty (Invariant m a (run m horizon time sample)) := by
  obtain ⟨b, hb, hbatch⟩ := eventually_certificate_main_batch a ha haUpper
  obtain ⟨c, hscale⟩ := Filter.eventually_atTop.mp (MainRows.eventually_mainScale (a / 3) (by linarith))
  refine ⟨max b (max c AutomaticJobCreation.threshold), hb.trans (le_max_left _ _), ?_⟩
  intro m hm horizon time sample
  have hbm : b ≤ m := (le_max_left _ _).trans hm
  have hcm : c ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hauto : AutomaticJobCreation.threshold ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  have hm1 := hb.trans hbm
  induction time with
  | zero => exact ⟨initial_invariant m hm1 a⟩
  | succ time ih =>
      obtain ⟨invariant⟩ := ih
      have hN := hauto.trans invariant.certificate.core.cursor_lower
      have hmainScale := hscale (run m horizon time sample).physical.cursor
        (hcm.trans invariant.certificate.core.cursor_lower)
      have hlarge : 12 ≤ a * Real.sqrt ((run m horizon time sample).physical.cursor : ℝ) := by
        linarith [hmainScale.lowerWidth]
      unfold run
      rw [QueryMachine.machineState_succ]
      exact invariant.step hm1 ha hN hlarge (run_records hm1 horizon time sample)
        (run_startedAssigned hm1 horizon time sample) (run_deadlineChecks m horizon time sample)
        (run_regularLabels hm1 horizon time sample) (run_binWork hm1 horizon time sample)
        (run_uncachedBin m horizon time sample) (run_mainReserved_cached hm1 horizon time sample)
        (run_queueRegistered m horizon time sample)
        (hbatch m hbm _ invariant.certificate invariant.frame (run_denseMainPositions hm1 horizon time sample))
        horizon _

end

end TailPacking.RuntimeGeometry
