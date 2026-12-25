import ProofFormalization.RuntimeCache
import ProofFormalization.AllocationCertificates

/-! All bins due at the physical cursor have been cached before processing it. -/

namespace TailPacking.ConstructionRuntime

open PackingState Scheduling

noncomputable section

def AfterRevelation (phase : Phase) : Prop :=
  phase = .checkLoads ∨ phase = .allocations ∨ phase = .selectRow ∨ phase = .height ∨
    phase = .prepareSplit ∨ phase = .split ∨ phase = .advance

def DueCached (m : ℕ) (runtime : State) : Prop :=
  AfterRevelation runtime.phase → RevealSchedule.dueBins m runtime.physical.cursor ⊆ runtime.cached

theorem initial_dueCached (m : ℕ) : DueCached m (initial m) := by
  simp [DueCached, AfterRevelation, initial]

theorem dueCached_of_other_phase {m : ℕ} {runtime : State}
    (hphase : ¬ AfterRevelation runtime.phase) : DueCached m runtime := fun h => (hphase h).elim

theorem dueCached_of_same_cursor {m : ℕ} {before after : State}
    (hdue : RevealSchedule.dueBins m before.physical.cursor ⊆ before.cached)
    (hcursor : after.physical.cursor = before.physical.cursor)
    (hcached : before.cached ⊆ after.cached) : DueCached m after := by
  intro _
  rw [hcursor]
  exact hdue.trans hcached

theorem step_dueCached (m horizon : ℕ) (runtime : State) (reply : QueryMachine.Reply)
    (h : DueCached m runtime) : DueCached m (step m horizon runtime reply) := by
  classical
  have hcached := step_cached_mono m horizon runtime reply
  cases hphase : runtime.phase <;> simp only [step, hphase]
  · split <;> apply dueCached_of_other_phase <;> simp [AfterRevelation]
  · cases hnext : RevealSchedule.nextDue m runtime.physical.cursor runtime.cached with
    | none =>
      exact dueCached_of_same_cursor ((RevealSchedule.nextDue_none_iff _ _ _).mp hnext) rfl
        (Finset.Subset.refl _)
    | some bin => apply dueCached_of_other_phase; simp [prepareQuota, AfterRevelation]
  · cases hqueue : runtime.quotaQueue with
    | nil =>
      simp only
      unfold finishQuotas
      split
      · apply dueCached_of_other_phase; simp [cacheBad, AfterRevelation]
      · split_ifs <;> apply dueCached_of_other_phase <;> simp [cacheBad, AfterRevelation]
    | cons key rest =>
      apply dueCached_of_other_phase
      simp [AfterRevelation]
  · unfold finishPermutation
    split <;> apply dueCached_of_other_phase <;> simp [cacheBad, AfterRevelation]
  · apply dueCached_of_same_cursor (h (by simp [AfterRevelation, hphase])) (checkLoads_cursor _)
    simpa only [step, hphase] using hcached
  · cases hqueue : runtime.allocationQueue with
    | nil =>
      exact dueCached_of_same_cursor (h (by simp [AfterRevelation, hphase])) rfl (Finset.Subset.refl _)
    | cons key rest =>
      simp only
      apply dueCached_of_same_cursor (h (by simp [AfterRevelation, hphase]))
      · exact checkAllocation_cursor _ _ _
      · simpa only [step, hphase, hqueue] using hcached
  · apply dueCached_of_same_cursor (h (by simp [AfterRevelation, hphase])) (selectRow_cursor _ _)
    simpa only [step, hphase] using hcached
  · apply dueCached_of_same_cursor (h (by simp [AfterRevelation, hphase])) (finishHeight_cursor _ _)
    simpa only [step, hphase] using hcached
  · apply dueCached_of_same_cursor (h (by simp [AfterRevelation, hphase])) (prepareSplit_cursor _)
    simpa only [step, hphase] using hcached
  · apply dueCached_of_same_cursor (h (by simp [AfterRevelation, hphase])) (finishSplit_cursor _ _)
    simpa only [step, hphase] using hcached
  · split <;> apply dueCached_of_other_phase <;> simp [fail, AfterRevelation]
  · exact h
  · exact h

theorem run_dueCached (m horizon time : ℕ) (sample : AdaptiveQueries.Sample) :
    DueCached m (run m horizon time sample) := by
  induction time with
  | zero => exact initial_dueCached m
  | succ time ih =>
    unfold run
    rw [QueryMachine.machineState_succ]
    exact step_dueCached m horizon _ _ ih

theorem run_due_bin_cached {m horizon time bin : ℕ} {sample : AdaptiveQueries.Sample}
    (hphase : AfterRevelation (run m horizon time sample).phase)
    (hbin : bin ∈ RevealSchedule.dueBins m (run m horizon time sample).physical.cursor) :
    bin ∈ (run m horizon time sample).cached := run_dueCached m horizon time sample hphase hbin

/-- A missing look-ahead certificate is impossible in a sufficiently late
actual main-selection phase. A cached bad certificate is kept distinct. -/
theorem eventually_run_main_bins_cached :
    ∃ S₀ : ℕ, 1 ≤ S₀ ∧ ∀ m horizon time : ℕ, 1 ≤ m →
      ∀ sample : AdaptiveQueries.Sample, S₀ ≤ (run m horizon time sample).physical.cursor →
      AfterRevelation (run m horizon time sample).phase → ∀ bin,
      Bins.binStart m bin ≤ (run m horizon time sample).physical.cursor →
      bin ∈ (run m horizon time sample).cached ∧ bin + 1 ∈ (run m horizon time sample).cached := by
  obtain ⟨S₀, hS₀, hlook⟩ := RevealSchedule.eventually_main_lookahead_due
  refine ⟨S₀, hS₀, ?_⟩
  intro m horizon time hm sample hS hphase bin hbin
  have h := hlook m _ bin hm hS hbin
  have hdue := RevealSchedule.dueBins_mono hm (Nat.sub_le (run m horizon time sample).physical.cursor 1)
  exact ⟨run_due_bin_cached hphase (hdue h.1), run_due_bin_cached hphase (hdue h.2)⟩

end

end TailPacking.ConstructionRuntime
