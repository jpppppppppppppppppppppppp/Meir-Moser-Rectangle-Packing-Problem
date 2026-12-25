import ProofFormalization.RuntimeBinTiming

/-! Persistent whole-bin certificates and one-time bin revelation in the
actual query-driven program. -/

namespace TailPacking.ConstructionRuntime

open Set PackingState Scheduling

noncomputable section

theorem step_cached_mono (m horizon : ℕ) (state : State) (reply : QueryMachine.Reply) :
    state.cached ⊆ (step m horizon state reply).cached := by
  classical
  cases hphase : state.phase <;> simp only [step, hphase]
  all_goals try simp only [finishQuotas, cacheBad, finishPermutation, checkLoads, checkAllocation,
    chooseMain, chooseInherited, selectRow, finishHeight, prepareSplit, finishSplit, prepareQuota, fail]
  all_goals repeat' ((try dsimp only); split)
  all_goals try dsimp only
  all_goals first | exact Finset.subset_insert _ _ | exact Finset.Subset.refl _

theorem run_cached_mono (m horizon : ℕ) (sample : AdaptiveQueries.Sample) :
    Monotone (fun time => (run m horizon time sample).cached) := by
  apply monotone_nat_of_le_succ
  intro time
  unfold run
  rw [QueryMachine.machineState_succ]
  exact step_cached_mono m horizon _ _

def UncachedBin (state : State) : Prop :=
  state.phase = .quota ∨ state.phase = .permutation → state.currentBin ∉ state.cached

theorem uncachedBin_of_positive_rank (state : State) (h : 0 < phaseRank state.phase) : UncachedBin state := by
  rintro (hphase | hphase) <;> simp [hphase, phaseRank] at h

theorem finishQuotas_uncachedBin {m : ℕ} {state : State} (h : UncachedBin state)
    (hphase : state.phase = .quota) : UncachedBin (finishQuotas m state) := by
  unfold finishQuotas
  split
  · intro hnew
    simp [cacheBad] at hnew
  · split
    · intro _
      exact h (Or.inl hphase)
    · intro hnew
      simp [cacheBad] at hnew

theorem step_uncachedBin (m horizon : ℕ) (state : State) (reply : QueryMachine.Reply)
    (h : UncachedBin state) : UncachedBin (step m horizon state reply) := by
  cases hphase : state.phase <;> simp only [step, hphase]
  · split <;> intro hnew <;> simp at hnew
  · cases hnext : RevealSchedule.nextDue m state.physical.cursor state.cached with
    | none => intro hnew; simp at hnew
    | some bin =>
      intro _
      exact (RevealSchedule.nextDue_some_spec hnext).2.1
  · cases hqueue : state.quotaQueue with
    | nil => exact finishQuotas_uncachedBin h hphase
    | cons key rest => intro _; exact h (Or.inl hphase)
  · unfold finishPermutation
    split <;> intro hnew <;> simp [cacheBad] at hnew
  · exact uncachedBin_of_positive_rank _ (lt_of_lt_of_le (by norm_num) (checkLoads_rank state))
  · cases hqueue : state.allocationQueue with
    | nil => apply uncachedBin_of_positive_rank; norm_num [phaseRank]
    | cons key rest =>
      have hrank := checkAllocation_rank m { state with allocationQueue := rest } key
      have hrank' : 2 ≤ phaseRank (checkAllocation m { state with allocationQueue := rest } key).phase := by
        simpa only [hphase, phaseRank] using hrank
      simpa only [hphase] using uncachedBin_of_positive_rank
        (checkAllocation m { state with allocationQueue := rest } key)
        (lt_of_lt_of_le (by norm_num : 0 < 2) hrank')
  · exact uncachedBin_of_positive_rank _ (lt_of_lt_of_le (by norm_num) (selectRow_rank m state))
  · exact uncachedBin_of_positive_rank _ (lt_of_lt_of_le (by norm_num) (finishHeight_rank state _))
  · exact uncachedBin_of_positive_rank _ (lt_of_lt_of_le (by norm_num) (prepareSplit_rank state))
  · exact uncachedBin_of_positive_rank _ (lt_of_lt_of_le (by norm_num) (finishSplit_rank state _))
  · split <;> intro hnew <;> simp [fail] at hnew
  · exact h
  · exact h

theorem run_uncachedBin (m horizon time : ℕ) (sample : AdaptiveQueries.Sample) :
    UncachedBin (run m horizon time sample) := by
  induction time with
  | zero => intro hnew; simp [run_zero, initial] at hnew
  | succ time ih =>
    unfold run
    rw [QueryMachine.machineState_succ]
    exact step_uncachedBin m horizon _ _ ih

theorem finishPermutation_caches_bin (m : ℕ) (state : State) (mark : ℝ) :
    state.currentBin ∈ (finishPermutation m state mark).cached := by
  unfold finishPermutation
  split <;> exact Finset.mem_insert_self _ _

theorem run_after_permutation_cached {m horizon time : ℕ} {sample : AdaptiveQueries.Sample}
    (h : (run m horizon time sample).phase = .permutation) :
    (run m horizon time sample).currentBin ∈ (run m horizon (time + 1) sample).cached := by
  unfold run
  rw [QueryMachine.machineState_succ]
  change (run m horizon time sample).currentBin ∈ (step m horizon (run m horizon time sample) _).cached
  simp only [step, h]
  exact finishPermutation_caches_bin _ _ _

theorem permutation_not_previously_requested {m horizon time : ℕ} {sample : AdaptiveQueries.Sample}
    (hphase : (run m horizon time sample).phase = .permutation)
    (previous : ℕ) (hprevious : previous < time) :
    command (run m horizon previous sample) ≠
      some (RuntimeKeys.permutation (run m horizon time sample).currentBin) := by
  intro hcommand
  have hprev := command_permutation hcommand
  have hmem := run_after_permutation_cached hprev.1
  rw [hprev.2] at hmem
  have hlater := run_cached_mono m horizon sample (show previous + 1 ≤ time by omega) hmem
  exact run_uncachedBin m horizon time sample (Or.inr hphase) hlater

theorem permutation_cache_miss {m horizon time : ℕ} {sample : AdaptiveQueries.Sample}
    (hphase : (run m horizon time sample).phase = .permutation) :
    ¬ QueryMachine.cacheHit
      (AdaptiveQueries.history (QueryMachine.policy (QueryMachine.stateDecision (initial m) command (step m horizon)))
        time sample)
      (QueryMachine.businessKey (RuntimeKeys.permutation (run m horizon time sample).currentBin)) := by
  rw [QueryMachine.cacheHit_iff_previously_requested]
  rintro ⟨previous, hrequest⟩
  exact permutation_not_previously_requested hphase previous previous.isLt hrequest

end

end TailPacking.ConstructionRuntime
