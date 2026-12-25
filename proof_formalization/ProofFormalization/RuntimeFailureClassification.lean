import ProofFormalization.RuntimeInvariant
import ProofFormalization.RuntimeBadCertificates
import ProofFormalization.RuntimeAllocationSuccess
import ProofFormalization.RuntimeDue
import ProofFormalization.RuntimeTermination

/-! Geometric and scheduling failures are eliminated from the actual runtime.
Cached certificate reasons retain their original source and test index. -/

namespace TailPacking.ConstructionRuntime

open PackingState Scheduling RuntimeGeometry

noncomputable section

def LoadFailure (runtime : State) (reason : Failure) : Prop :=
  (reason = .principalLoad runtime.physical.cursor ∧
      (85 / 100 : ℝ) < runtime.physical.registry.principalLoad runtime.physical.cursor) ∨
    (reason = .endpointLoad runtime.physical.cursor ∧
      (1 / 100 : ℝ) < runtime.physical.registry.endpointLoad runtime.physical.cursor)

theorem LoadFailure.random {runtime : State} {reason : Failure} (h : LoadFailure runtime reason) : reason.Random := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> trivial

def FailureStep (before after : State) : Prop :=
  ∀ reason, after.phase = .failure reason → before.phase = .failure reason ∨
    (before.phase = .checkLoads ∧ LoadFailure before reason) ∨
      ∃ bin, before.bad bin = some reason

theorem checkAllocation_failure_source {m : ℕ} {runtime : State} (key : PieceId)
    (hcached : ¬ ((runtime.physical.registry.records key).assignment.isSome ∨
      runtime.physical.cursor < Jobs.windowFirst (runtime.physical.registry.records key).height) →
      Bins.completeBins m (runtime.physical.registry.records key).height ⊆ runtime.cached)
    (hcard : requiredBinFailure runtime (Bins.completeBins m (runtime.physical.registry.records key).height) = none →
      (ActualJobAllocation.assignment runtime.physical.labels m (runtime.physical.registry.records key) key).card =
        (runtime.physical.registry.records key).demand) :
    ∀ reason, (checkAllocation m runtime key).phase = .failure reason →
      runtime.phase = .failure reason ∨ ∃ bin, runtime.bad bin = some reason := by
  classical
  intro reason hfailure
  unfold checkAllocation at hfailure
  dsimp only at hfailure
  split at hfailure
  · exact Or.inl hfailure
  · rename_i hneed
    split at hfailure
    · rename_i bad hbins
      have heq : bad = reason := by simpa only [fail, Phase.failure.injEq] using hfailure
      obtain ⟨bin, _, hbad⟩ := requiredBinFailure_some_cached (hcached hneed) hbins
      exact Or.inr ⟨bin, heq ▸ hbad⟩
    · rename_i hbins
      simpa only [if_pos (hcard hbins)] using Or.inl hfailure

theorem run_allocation_bins_cached {m : ℕ} (hm : 1 ≤ m) (horizon time : ℕ)
    (sample : AdaptiveQueries.Sample) {a : ℝ}
    (invariant : Invariant m a (run m horizon time sample))
    (hN : AutomaticJobCreation.threshold ≤ (run m horizon time sample).physical.cursor)
    (hphase : (run m horizon time sample).phase = .allocations)
    (hcomplete : ∀ H : ℝ, H ≤ 1 / (40 : ℝ)^4 →
      (run m horizon time sample).physical.cursor ∈ Windows.admissible H →
      Bins.completeBins m H ⊆ RevealSchedule.dueBins m (run m horizon time sample).physical.cursor)
    (key : PieceId) (hkey : key ∈ (run m horizon time sample).physical.registry.registered)
    (hneed : ¬ (((run m horizon time sample).physical.registry.records key).assignment.isSome ∨
      (run m horizon time sample).physical.cursor <
        Jobs.windowFirst ((run m horizon time sample).physical.registry.records key).height)) :
    Bins.completeBins m ((run m horizon time sample).physical.registry.records key).height ⊆
      (run m horizon time sample).cached := by
  let runtime := run m horizon time sample
  have core := invariant.certificate.core
  change ¬ ((runtime.physical.registry.records key).assignment.isSome ∨
    runtime.physical.cursor < Jobs.windowFirst (runtime.physical.registry.records key).height) at hneed
  have hnone : (runtime.physical.registry.records key).assignment = none := by
    cases heq : (runtime.physical.registry.records key).assignment with
    | none => rfl
    | some assigned => exact False.elim (hneed (Or.inl (by simp only [heq, Option.isSome_some])))
  have hstarted : (runtime.physical.registry.records key).started = false := by
    cases heq : (runtime.physical.registry.records key).started with
    | false => rfl
    | true =>
      obtain ⟨assigned, hassigned⟩ := run_startedAssigned hm horizon time sample key hkey heq
      change (runtime.physical.registry.records key).assignment = some assigned at hassigned
      rw [hnone] at hassigned
      cases hassigned
  have hjob := core.jobs_only key hkey
  have hactive := (core.waiting key hjob).1.mpr ⟨hkey, hstarted⟩
  have hsmall := (AutomaticJobCreation.assigned_parent_conditions core hN key hjob hactive).1.window
  have hpending := (core.pending key hkey hstarted).2
  rw [hnone] at hpending
  have heq : runtime.physical.cursor = Jobs.windowFirst (runtime.physical.registry.records key).height := by
    have hnot := not_or.mp hneed
    exact le_antisymm hpending (Nat.le_of_not_gt hnot.2)
  obtain ⟨index, heligible⟩ := (core.valid_records key hkey).2.2.2.1
  have hcurrent : runtime.physical.cursor ∈ Windows.admissible (runtime.physical.registry.records key).height := by
    rw [heq]
    exact Jobs.windowFirst_mem_of_eligible heligible
  exact (hcomplete _ hsmall hcurrent).trans (run_dueCached m horizon time sample (by simp [AfterRevelation, hphase]))

theorem chooseMain_failure_source {m : ℕ} {a : ℝ} {runtime : State}
    (certificate : Certificate m a runtime) (hm : 1 ≤ m)
    (batch : MainRows.MainRowBatch {i | runtime.physical.labels i = .main} m runtime.physical.cursor a
      (runtime.physical.geometry.rectangles .primary).shortSide)
    (hcached : {batch.bin, batch.bin + 1} ⊆ runtime.cached) :
    ∀ reason, (chooseMain m runtime).phase = .failure reason → ∃ bin, runtime.bad bin = some reason := by
  classical
  intro reason hfailure
  cases hbins : requiredBinFailure runtime {batch.bin, batch.bin + 1} with
  | none =>
    rw [(certificate.chooseMain_selection hm batch hbins).1] at hfailure
    cases hfailure
  | some bad =>
    have hbin := MainSelectionMeasurability.containingBin_unique hm batch.bin_start batch.bin_end
    simp only [chooseMain, hbin, hbins, fail, Phase.failure.injEq] at hfailure
    obtain ⟨bin, _, hbad⟩ := requiredBinFailure_some_cached hcached hbins
    exact ⟨bin, hfailure ▸ hbad⟩

/-- The only newly reached failures are actual current-index load tests or
uses of a previously cached bad certificate. -/
theorem run_step_failure_source {m : ℕ} (hm : 7 ≤ m) (horizon time : ℕ)
    (sample : AdaptiveQueries.Sample) {a : ℝ}
    (invariant : Invariant m a (run m horizon time sample))
    (hN : AutomaticJobCreation.threshold ≤ (run m horizon time sample).physical.cursor)
    (hcomplete : ∀ H : ℝ, H ≤ 1 / (40 : ℝ)^4 →
      (run m horizon time sample).physical.cursor ∈ Windows.admissible H →
      Bins.completeBins m H ⊆ RevealSchedule.dueBins m (run m horizon time sample).physical.cursor)
    (hlook : (run m horizon time sample).phase = .selectRow → ∀ bin,
      Bins.binStart m bin ≤ (run m horizon time sample).physical.cursor →
      bin ∈ (run m horizon time sample).cached ∧ bin + 1 ∈ (run m horizon time sample).cached)
    (hprepare : ∀ row, (run m horizon time sample).row = some row →
      RowReady m a (run m horizon time sample) row →
      prepareSplit (run m horizon time sample) = {run m horizon time sample with phase := .split})
    (hbatch : (run m horizon time sample).physical.labels (run m horizon time sample).physical.cursor = .main →
      Nonempty (MainRows.MainRowBatch {i | (run m horizon time sample).physical.labels i = .main} m
        (run m horizon time sample).physical.cursor a
        ((run m horizon time sample).physical.geometry.rectangles .primary).shortSide))
    (reply : QueryMachine.Reply) :
    FailureStep (run m horizon time sample) (step m horizon (run m horizon time sample) reply) := by
  classical
  have hm1 : 1 ≤ m := by omega
  let runtime := run m horizon time sample
  change FailureStep runtime (step m horizon runtime reply)
  intro reason hfailure
  cases hphase : runtime.phase <;> simp only [step, hphase] at hfailure
  case checkLoads =>
    unfold checkLoads at hfailure
    split at hfailure
    · rename_i hload
      have heq : Failure.principalLoad runtime.physical.cursor = reason := by
        simpa only [fail, Phase.failure.injEq] using hfailure
      exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨heq.symm, hload⟩⟩)
    · split at hfailure
      · rename_i hload
        have heq : Failure.endpointLoad runtime.physical.cursor = reason := by
          simpa only [fail, Phase.failure.injEq] using hfailure
        exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨heq.symm, hload⟩⟩)
      · cases hfailure
  case allocations =>
    cases hqueue : runtime.allocationQueue with
    | nil => simp only [hqueue] at hfailure; cases hfailure
    | cons key rest =>
      simp only [hqueue] at hfailure
      have hkey := run_queueRegistered m horizon time sample key (by
        change key ∈ runtime.allocationQueue
        rw [hqueue]
        exact List.mem_cons_self)
      have hcached := run_allocation_bins_cached hm1 horizon time sample invariant hN hphase hcomplete key hkey
      have hcard := run_required_bins_assignment_card hm horizon time sample invariant.frame.creation_early
        invariant.certificate.core.valid_records key hkey (invariant.retained key hkey)
      rcases checkAllocation_failure_source (runtime := {runtime with phase := .allocations, allocationQueue := rest})
        key (fun hneed => hcached hneed) (fun hbins => hcard hbins) reason hfailure with hold | hbad
      · cases hold
      · exact Or.inr (Or.inr hbad)
  case selectRow =>
    unfold selectRow at hfailure
    split at hfailure
    · cases hfailure
    · rename_i hunplaced
      cases hlabel : runtime.physical.labels runtime.physical.cursor with
      | unrevealed =>
        exact False.elim ((run_regularLabels hm1 horizon time sample).2 runtime.physical.cursor hlabel)
      | main =>
        simp only [hlabel] at hfailure
        obtain ⟨batch⟩ := hbatch hlabel
        have hc := hlook hphase batch.bin batch.bin_start
        have hc' : {batch.bin, batch.bin + 1} ⊆ runtime.cached := by
          intro bin hb
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact hc.1
          · simpa only [Finset.mem_singleton.mp hb] using hc.2
        exact Or.inr (Or.inr (chooseMain_failure_source invariant.certificate hm1 batch hc' reason hfailure))
      | inherited key =>
        simp only [hlabel] at hfailure
        have records := run_records hm1 horizon time sample
        have deadlines := run_beforeCut_deadlinesChecked (m := m) (horizon := horizon) (time := time)
          (sample := sample) (Or.inl hphase)
        obtain ⟨_, hjob, hactive, _, indices, hassigned, _, _⟩ :=
          Physical.State.unplaced_inherited_selects_waiting invariant.certificate.core records.sources records.canonical
            (run_startedAssigned hm1 horizon time sample) deadlines hunplaced key hlabel
        obtain ⟨_, _, hp, _, _⟩ := invariant.certificate.chooseInherited_ready hN key hjob hactive indices hassigned
        rw [hp] at hfailure
        cases hfailure
  case height =>
    obtain ⟨hparent, batch, hselected, hnext, hbefore⟩ := invariant.readiness.height hphase
    obtain ⟨_, _, hp, _, _⟩ := invariant.certificate.finishHeight_ready hm1 hparent invariant.frame.primary_active
      batch hselected hnext hbefore (reply.getD 0)
    rw [hp] at hfailure
    cases hfailure
  case prepareSplit =>
    obtain ⟨row, hrow, ready⟩ := invariant.readiness.cut (Or.inl hphase)
    rw [hprepare row hrow ready] at hfailure
    cases hfailure
  case split =>
    obtain ⟨row, hrow, ready⟩ := invariant.readiness.cut (Or.inr hphase)
    rw [(ready.finish_values hrow (reply.getD 0)).1] at hfailure
    cases hfailure
  case advance =>
    have htile := (invariant.advance hphase).1
    change PieceId.tile runtime.physical.cursor ∈ runtime.physical.geometry.active at htile
    simp only [if_pos htile] at hfailure
    cases hfailure
  case failure old => exact Or.inl hfailure
  all_goals try simp only [finishQuotas, finishPermutation, cacheBad, prepareQuota] at hfailure
  all_goals repeat' split at hfailure
  all_goals cases hfailure

/-- All local scale and cache premises are discharged uniformly along the
actual run. Only the original positive width parameter remains. -/
theorem eventually_run_failureStep (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 7 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ horizon time sample,
      FailureStep (run m horizon time sample) (run m horizon (time + 1) sample) := by
  obtain ⟨b, _, hinvariant⟩ := eventually_run_invariant a ha haUpper
  obtain ⟨c, _, hbatch⟩ := eventually_certificate_main_batch a ha haUpper
  obtain ⟨d, _, hprepare⟩ := eventually_prepareSplit_succeeds a ha
  obtain ⟨e, _, hcomplete⟩ := RevealSchedule.eventually_complete_bins_due_before_members
  obtain ⟨f, _, hlook⟩ := eventually_run_main_bins_cached
  refine ⟨b + c + d + e + f + AutomaticJobCreation.threshold + 7, by omega, ?_⟩
  intro m hm horizon time sample
  have hm7 : 7 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  obtain ⟨invariant⟩ := hinvariant m (by omega) horizon time sample
  have hc := invariant.certificate.core.cursor_lower
  have hN : AutomaticJobCreation.threshold ≤ (run m horizon time sample).physical.cursor := by omega
  have hstep := run_step_failure_source hm7 horizon time sample invariant hN
    (fun H hsmall heligible bin hbin =>
      (RevealSchedule.dueBins_mono hm1 (Nat.sub_le _ 1))
        (hcomplete m _ hm1 (by omega) H hsmall heligible bin hbin))
    (fun hphase => hlook m horizon time hm1 sample (by omega) (by simp [AfterRevelation, hphase]))
    (hprepare m (by omega) _ invariant.certificate)
    (hbatch m (by omega) _ invariant.certificate invariant.frame (run_denseMainPositions hm1 horizon time sample))
  unfold run
  rw [QueryMachine.machineState_succ]
  exact hstep _

def FailureOrigin (m : ℕ) (runtime : State) (reason : Failure) : Prop :=
  (runtime.phase = .checkLoads ∧ LoadFailure runtime reason) ∨
    ∃ bin, BadCertificate m runtime bin reason

theorem FailureOrigin.random {m : ℕ} {runtime : State} {reason : Failure}
    (h : FailureOrigin m runtime reason) : reason.Random := by
  rcases h with hload | ⟨bin, hbad⟩
  · exact hload.2.random
  · exact hbad.random

/-- Every actual failed execution has an actual earlier load test or earlier
bad-certificate creation as its cause, with the original bin index preserved. -/
theorem eventually_run_failure_origin (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 7 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ horizon time sample reason,
      (run m horizon time sample).phase = .failure reason →
      ∃ previous < time, FailureOrigin m (run m horizon previous sample) reason := by
  obtain ⟨m₀, hm₀, hstep⟩ := eventually_run_failureStep a ha haUpper
  refine ⟨m₀, hm₀, ?_⟩
  intro m hm horizon time sample reason hfailure
  induction time with
  | zero => simp [run_zero, initial] at hfailure
  | succ time ih =>
    rcases hstep m hm horizon time sample reason hfailure with hold | hload | ⟨bin, hbad⟩
    · obtain ⟨previous, hp, horigin⟩ := ih hold
      exact ⟨previous, Nat.lt_succ_of_lt hp, horigin⟩
    · exact ⟨time, Nat.lt_succ_self time, Or.inl hload⟩
    · obtain ⟨previous, hp, horigin⟩ := run_bad_cached_origin m horizon time sample bin reason hbad
      exact ⟨previous, Nat.lt_succ_of_lt hp, Or.inr ⟨bin, horigin⟩⟩

theorem eventually_run_failure_random (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 7 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ horizon time sample reason,
      (run m horizon time sample).phase = .failure reason → reason.Random := by
  obtain ⟨m₀, hm₀, horigin⟩ := eventually_run_failure_origin a ha haUpper
  refine ⟨m₀, hm₀, ?_⟩
  intro m hm horizon time sample reason hfailure
  obtain ⟨_, _, h⟩ := horigin m hm horizon time sample reason hfailure
  exact h.random

end

end TailPacking.ConstructionRuntime
