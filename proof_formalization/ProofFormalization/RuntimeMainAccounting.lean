import ProofFormalization.RuntimeMainSupport

/-! Committed main rows plus the pending row are charged at the actual height query. -/
namespace TailPacking.RuntimeMain

open Set PackingState Scheduling ConstructionRuntime ConstructionRuntimeMeasurability PrincipalLedger
open scoped BigOperators

noncomputable section
set_option maxHeartbeats 1200000
attribute [local instance] Classical.propDecidable

def pendingLoad (N : ℕ) (runtime : ConstructionRuntime.State) : ℝ :=
  if (runtime.phase = .prepareSplit ∨ runtime.phase = .split) ∧ runtime.parent = none then
    match runtime.row with
    | none => 0
    | some row => (rowEntry row none).load N
  else 0

def rawQueryLoad (origin horizon N time : ℕ) (sample : AdaptiveQueries.Sample) : ℝ :=
  ∑ index ∈ Finset.range time, QueryMainGroups.requestedGroupLoad (runtimeDecision origin horizon)
    (members origin horizon) (reference origin horizon) (heightKey origin horizon) N index sample

theorem entry_load_nonneg (entry : Entry) (N : ℕ) : 0 ≤ entry.load N :=
  Finset.sum_nonneg (fun _ _ => Jobs.fractionalLoad_nonneg _ _ _)

theorem pendingLoad_nonneg (N : ℕ) (runtime : ConstructionRuntime.State) : 0 ≤ pendingLoad N runtime := by
  unfold pendingLoad
  split
  · split
    · exact le_rfl
    · exact entry_load_nonneg _ _
  · exact le_rfl

theorem raw_requested_load_nonneg (origin horizon N time : ℕ) (sample : AdaptiveQueries.Sample) :
    0 ≤ QueryMainGroups.requestedGroupLoad (runtimeDecision origin horizon)
      (members origin horizon) (reference origin horizon) (heightKey origin horizon) N time sample := by
  rw [requestedGroupLoad_eq_actual]
  exact Finset.sum_nonneg (fun _ _ => Jobs.fractionalLoad_nonneg _ _ _)

theorem pendingLoad_other (N : ℕ) (runtime : ConstructionRuntime.State)
    (hprepare : runtime.phase ≠ .prepareSplit) (hsplit : runtime.phase ≠ .split) : pendingLoad N runtime = 0 := by
  simp only [pendingLoad, hprepare, hsplit, false_or, false_and, ↓reduceIte]

theorem pendingLoad_fail (N : ℕ) (runtime : ConstructionRuntime.State) (reason : Failure) :
    pendingLoad N (fail runtime reason) = 0 := by simp [pendingLoad, fail]

theorem pendingLoad_prepareSplit_le (N : ℕ) (runtime : ConstructionRuntime.State)
    (hphase : runtime.phase = .prepareSplit) : pendingLoad N (prepareSplit runtime) ≤ pendingLoad N runtime := by
  have hnonneg := pendingLoad_nonneg N runtime
  unfold prepareSplit
  split
  · simpa only [pendingLoad_fail] using hnonneg
  · split_ifs
    · simpa only [pendingLoad_fail] using hnonneg
    · simpa only [pendingLoad_fail] using hnonneg
    · simp only [pendingLoad, hphase, true_or, true_and, or_true, le_refl]

theorem pendingLoad_nonsplit_nonheight (m horizon N : ℕ) (runtime : ConstructionRuntime.State)
    (reply : QueryMachine.Reply) (hheight : runtime.phase ≠ .height) (hsplit : runtime.phase ≠ .split) :
    pendingLoad N (step m horizon runtime reply) ≤ pendingLoad N runtime := by
  cases hphase : runtime.phase <;> simp only [step, hphase]
  case height => exact False.elim (hheight hphase)
  case split => exact False.elim (hsplit hphase)
  case prepareSplit => exact pendingLoad_prepareSplit_le N runtime hphase
  case success => exact le_rfl
  case failure => exact le_rfl
  all_goals try simp only [finishQuotas, cacheBad, finishPermutation, checkLoads, checkAllocation,
    chooseMain, chooseInherited, selectRow, prepareQuota, fail]
  all_goals repeat' split
  all_goals simp [pendingLoad, hphase]

theorem pendingLoad_finishHeight_le {origin horizon time : ℕ} {sample : AdaptiveQueries.Sample}
    (hphase : (run origin horizon time sample).phase = .height)
    (hmark : AdaptiveQueries.nextMark (runtimePolicy origin horizon) time sample ∈ Ico (0 : ℝ) 1)
    (N : ℕ) : pendingLoad N (run origin horizon (time + 1) sample) ≤
      QueryMainGroups.requestedGroupLoad (runtimeDecision origin horizon)
        (members origin horizon) (reference origin horizon) (heightKey origin horizon) N time sample := by
  rw [run_after_height hphase]
  unfold finishHeight
  dsimp only
  split
  · rw [pendingLoad_fail]
    exact raw_requested_load_nonneg _ _ _ _ _
  · rename_i row hrow
    have heq := checked_height_load hphase row hrow hmark N
    by_cases hparent : (run origin horizon time sample).parent = none
    · simp only [pendingLoad, true_or, hparent, and_self, ↓reduceIte]
      exact heq.le
    · simp only [pendingLoad, true_or, hparent, and_false, ↓reduceIte]
      exact raw_requested_load_nonneg _ _ _ _ _

theorem mainEntriesLoad_cons (entries : List Entry) (row : RowOperation.PrescribedRow)
    (parent : Option PieceId) (N : ℕ) :
    mainEntriesLoad (rowEntry row parent :: entries) N =
      mainEntriesLoad entries N + if parent = none then (rowEntry row none).load N else 0 := by
  cases parent <;> simp [mainEntriesLoad, rowEntry, add_comm]

theorem pendingLoad_split (N : ℕ) (runtime : ConstructionRuntime.State)
    (hphase : runtime.phase = .split) (row : RowOperation.PrescribedRow) (hrow : runtime.row = some row) :
    pendingLoad N runtime = if runtime.parent = none then (rowEntry row none).load N else 0 := by
  simp only [pendingLoad, hphase, or_true, true_and, hrow]

def RowOccurred (origin horizon time : ℕ) (sample : AdaptiveQueries.Sample) (entry : Entry) : Prop :=
  ∃ index < time, (run origin horizon index sample).phase = .split ∧
    ∃ row, (run origin horizon index sample).row = some row ∧
      entry = rowEntry row (run origin horizon index sample).parent

theorem RowOccurred.mono {origin horizon first last : ℕ} {sample : AdaptiveQueries.Sample} {entry : Entry}
    (h : RowOccurred origin horizon first sample entry) (horder : first ≤ last) :
    RowOccurred origin horizon last sample entry := by
  obtain ⟨index, hindex, hphase, row, hrow, heq⟩ := h
  exact ⟨index, hindex.trans_le horder, hphase, row, hrow, heq⟩

theorem run_main_accounting {m : ℕ} {a : ℝ} (horizon time N : ℕ) (sample : AdaptiveQueries.Sample)
    (hlarge : AutomaticJobCreation.threshold ≤ m)
    (hinvariant : ∀ index ≤ time, Nonempty (RuntimeGeometry.Invariant m a (run m horizon index sample)))
    (hmarks : ∀ index < time, AdaptiveQueries.nextMark (runtimePolicy m horizon) index sample ∈ Ico (0 : ℝ) 1) :
    ∃ entries, Trace m (run m horizon time sample).physical entries ∧
      (∀ entry ∈ entries, RowOccurred m horizon time sample entry) ∧
      mainEntriesLoad entries N + pendingLoad N (run m horizon time sample) ≤ rawQueryLoad m horizon N time sample := by
  induction time with
  | zero =>
      refine ⟨[], .initial, by simp, ?_⟩
      simp [run_zero, initial, pendingLoad, mainEntriesLoad, rawQueryLoad]
  | succ time ih =>
      obtain ⟨entries, trace, occurred, hbound⟩ := ih (fun index hi => hinvariant index (by omega))
        (fun index hi => hmarks index (by omega))
      obtain ⟨invariant⟩ := hinvariant time (by omega)
      have hN := hlarge.trans (run_cursor_bounds m horizon time sample).1
      have hstep := QueryMachine.machineState_succ (initial m) command (step m horizon) time sample
      change run m horizon (time + 1) sample = step m horizon (run m horizon time sample)
        (QueryMachine.actualReply (runtimeDecision m horizon) time sample) at hstep
      have hsum : rawQueryLoad m horizon N (time + 1) sample = rawQueryLoad m horizon N time sample +
          QueryMainGroups.requestedGroupLoad (runtimeDecision m horizon) (members m horizon)
            (reference m horizon) (heightKey m horizon) N time sample := by
        exact Finset.sum_range_succ _ _
      have hnonneg := raw_requested_load_nonneg m horizon N time sample
      by_cases hsplit : (run m horizon time sample).phase = .split
      · obtain ⟨row, hrow, ready⟩ := invariant.readiness.cut (Or.inr hsplit)
        let newEntries := rowEntry row (run m horizon time sample).parent :: entries
        have htrace : Trace m (run m horizon (time + 1) sample).physical newEntries := by
          rw [hstep, step, hsplit]
          exact trace.finish_ready invariant.certificate.core hN row hrow ready _
        refine ⟨newEntries, htrace, ?_, ?_⟩
        · intro entry he
          rcases List.mem_cons.mp he with rfl | he
          · exact ⟨time, Nat.lt_succ_self _, hsplit, row, hrow, rfl⟩
          · exact (occurred entry he).mono (Nat.le_succ _)
        · have hphase : (run m horizon (time + 1) sample).phase = .advance := by
            rw [hstep, step, hsplit]
            exact (ready.finish_values hrow _).1
          have hpending : pendingLoad N (run m horizon (time + 1) sample) = 0 := by
            apply pendingLoad_other <;> simp [hphase]
          rw [hpending, add_zero, hsum]
          change mainEntriesLoad (rowEntry row (run m horizon time sample).parent :: entries) N ≤ _
          rw [mainEntriesLoad_cons, ← pendingLoad_split N _ hsplit row hrow]
          linarith
      · have hb := PrincipalLedger.nonSplit_bookkeeping m horizon (run m horizon time sample)
          (QueryMachine.actualReply (runtimeDecision m horizon) time sample) hsplit
        have htrace : Trace m (run m horizon (time + 1) sample).physical entries := by
          rw [hstep]
          exact trace.bookkeeping _ hb.1 hb.2 (step_registry_persists m horizon _ _)
        refine ⟨entries, htrace, fun entry he => (occurred entry he).mono (Nat.le_succ _), ?_⟩
        by_cases hheight : (run m horizon time sample).phase = .height
        · have hold : pendingLoad N (run m horizon time sample) = 0 := by
            apply pendingLoad_other <;> simp [hheight]
          have hnew := pendingLoad_finishHeight_le hheight (hmarks time (Nat.lt_succ_self _)) N
          rw [hold, add_zero] at hbound
          rw [hsum]
          linarith
        · have hnew := pendingLoad_nonsplit_nonheight m horizon N (run m horizon time sample)
            (QueryMachine.actualReply (runtimeDecision m horizon) time sample) hheight hsplit
          rw [← hstep] at hnew
          rw [hsum]
          linarith

theorem eventually_actual_main_ledger_bound (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀, ∀ horizon time N : ℕ, ∀ positions : Finset ℕ,
      (40 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ) → CoversPositiveSources N positions →
      ∀ᵐ sample ∂AdaptiveQueries.sampleLaw,
        ∃ entries, Trace m (run m horizon time sample).physical entries ∧
          (∀ entry ∈ entries, RowOccurred m horizon time sample entry) ∧
          mainEntriesLoad entries N ≤ queryLoad m horizon N time positions sample := by
  obtain ⟨b, hb, hinvariant⟩ := RuntimeGeometry.eventually_run_invariant a ha haUpper
  refine ⟨max b AutomaticJobCreation.threshold, hb.trans (le_max_left _ _), ?_⟩
  intro m hm horizon time N positions hS hcover
  have hbm := (le_max_left b AutomaticJobCreation.threshold).trans hm
  have hauto := (le_max_right b AutomaticJobCreation.threshold).trans hm
  have hall : ∀ᵐ sample ∂AdaptiveQueries.sampleLaw, ∀ index,
      AdaptiveQueries.nextMark (runtimePolicy m horizon) index sample ∈ Ico (0 : ℝ) 1 := by
    rw [MeasureTheory.ae_all_iff]
    exact RuntimeEndpoints.nextMark_ae_mem m horizon
  filter_upwards [hall] with sample hmarks
  obtain ⟨entries, trace, occurred, hbound⟩ := run_main_accounting horizon time N sample hauto
    (fun index _ => hinvariant m hbm horizon index sample) (fun index _ => hmarks index)
  have heq : rawQueryLoad m horizon N time sample = queryLoad m horizon N time positions sample := by
    apply Finset.sum_congr rfl
    intro index _
    obtain ⟨invariant⟩ := hinvariant m hbm horizon index sample
    exact invariant_requested_load_eq_band invariant (hmarks index) hS positions hcover
  refine ⟨entries, trace, occurred, ?_⟩
  rw [heq] at hbound
  linarith [pendingLoad_nonneg N (run m horizon time sample)]

end
end TailPacking.RuntimeMain
