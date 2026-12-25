import ProofFormalization.RuntimeLabels
import ProofFormalization.RuntimeQuotaMarks
import ProofFormalization.RuntimeRegistrationTime

/-! Whole-bin labels are immutable after their first actual revelation. -/

namespace TailPacking.ConstructionRuntime

open PackingState Scheduling

noncomputable section

theorem finishPermutation_labels_eq_on_cached {m : ℕ} (hm : 1 ≤ m) (runtime : State)
    (hnew : runtime.currentBin ∉ runtime.cached) (mark : ℝ) {i : ℕ}
    (hi : i ∈ LabelLedger.cachedPositions m runtime.cached) :
    (finishPermutation m runtime mark).physical.labels i = runtime.physical.labels i := by
  unfold finishPermutation
  split
  · rfl
  · exact LabelLedger.reveal_eq_on_cached hm runtime.physical.labels runtime.cached _ hnew _ hi

theorem step_labels_eq_on_cached {m : ℕ} (hm : 1 ≤ m) (horizon : ℕ) (runtime : State)
    (hnew : UncachedBin runtime) (reply : QueryMachine.Reply) {i : ℕ}
    (hi : i ∈ LabelLedger.cachedPositions m runtime.cached) :
    (step m horizon runtime reply).physical.labels i = runtime.physical.labels i := by
  cases hphase : runtime.phase <;> simp only [step, hphase]
  case permutation => exact finishPermutation_labels_eq_on_cached hm runtime (hnew (Or.inr hphase)) _ hi
  case split => exact congrFun (finishSplit_labels runtime _) i
  all_goals try simp only [finishQuotas, cacheBad, checkLoads, checkAllocation, chooseMain,
    chooseInherited, selectRow, finishHeight, prepareSplit, prepareQuota, fail]
  all_goals repeat' ((try dsimp only); split)
  all_goals rfl

theorem run_labels_eq_on_cached {m : ℕ} (hm : 1 ≤ m) (horizon : ℕ) (sample : AdaptiveQueries.Sample)
    {first last : ℕ} (horder : first ≤ last) {i : ℕ}
    (hi : i ∈ LabelLedger.cachedPositions m (run m horizon first sample).cached) :
    (run m horizon last sample).physical.labels i = (run m horizon first sample).physical.labels i := by
  induction last, horder using Nat.le_induction with
  | base => rfl
  | @succ last horder ih =>
    have hicached := LabelLedger.cachedPositions_mono (run_cached_mono m horizon sample horder) hi
    calc
      _ = (run m horizon last sample).physical.labels i := by
        unfold run
        rw [QueryMachine.machineState_succ]
        exact step_labels_eq_on_cached hm horizon _ (run_uncachedBin m horizon last sample) _ hicached
      _ = _ := ih

theorem run_binAssignedIndices_eq {m : ℕ} (hm : 1 ≤ m) (horizon : ℕ) (sample : AdaptiveQueries.Sample)
    {first last bin : ℕ} (horder : first ≤ last) (hbin : bin ∈ (run m horizon first sample).cached)
    (key : PieceId) :
    ActualJobAllocation.binAssignedIndices (run m horizon last sample).physical.labels m bin key =
      ActualJobAllocation.binAssignedIndices (run m horizon first sample).physical.labels m bin key := by
  classical
  apply Finset.filter_congr
  intro i hi
  rw [run_labels_eq_on_cached hm horizon sample horder
    (LabelLedger.mem_cachedPositions.mpr ⟨bin, hbin, hi⟩)]

/-- A successful actual permutation command gives its real finite labels and
its exact quota count, using the global shared coordinate of each input job. -/
theorem run_after_permutation_assigned_card {m horizon time : ℕ}
    {sample : AdaptiveQueries.Sample} (hphase : (run m horizon time sample).phase = .permutation)
    (hgood : BinRevelation.Good (run m horizon time sample).poolRegistry m
      (run m horizon time sample).currentBin (run m horizon time sample).quotaMarks)
    (key : PieceId) (hkey : key ∈ BinRevelation.pool (run m horizon time sample).poolRegistry m
      (run m horizon time sample).currentBin) :
    (ActualJobAllocation.binAssignedIndices (run m horizon (time + 1) sample).physical.labels m
      (run m horizon time sample).currentBin key).card =
      ActualJobAllocation.jobQuota m ((run m horizon time sample).poolRegistry.records key)
        (sampleQuotaMark sample key) (run m horizon time sample).currentBin := by
  have hmarks := run_quotaMarks_complete (Or.inl hphase) key hkey
  have hquery : command (run m horizon time sample) =
      some (RuntimeKeys.permutation (run m horizon time sample).currentBin) := by simp [command, hphase]
  have hstep := QueryMachine.machineState_query_step (initial m) command (step m horizon)
    time sample _ hquery
  change run m horizon (time + 1) sample =
    step m horizon (run m horizon time sample)
      (some (sample (QueryMachine.businessKey (RuntimeKeys.permutation (run m horizon time sample).currentBin)))) at hstep
  rw [hstep]
  simp only [step, hphase, Option.getD_some, finishPermutation, BinRevelation.evaluate, dif_pos hgood]
  rw [← hmarks]
  exact BinRevelation.reveal_assigned_card _ _ m _ _ hgood _ key hkey

end

end TailPacking.ConstructionRuntime
