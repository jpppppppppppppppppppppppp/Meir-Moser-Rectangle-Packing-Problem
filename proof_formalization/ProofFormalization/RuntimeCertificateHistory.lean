import ProofFormalization.RuntimeLabelHistory

/-! A cached good bin has a genuine, earlier successful permutation command. -/

namespace TailPacking.ConstructionRuntime

open PackingState Scheduling

noncomputable section

def GoodCacheStep (m : ℕ) (before after : State) : Prop :=
  ∀ bin, bin ∈ after.cached → after.bad bin = none →
    (bin ∈ before.cached ∧ before.bad bin = none) ∨
      (before.phase = .permutation ∧ before.currentBin = bin ∧
        BinRevelation.Good before.poolRegistry m before.currentBin before.quotaMarks)

theorem goodCacheStep_of_same {m : ℕ} {before after : State}
    (hcached : after.cached = before.cached) (hbad : after.bad = before.bad) : GoodCacheStep m before after := by
  intro bin hbin hgood
  exact Or.inl ⟨hcached ▸ hbin, by simpa only [hbad] using hgood⟩

theorem cacheBad_goodCacheStep (m : ℕ) (runtime : State) (reason : Failure) :
    GoodCacheStep m runtime (cacheBad runtime reason) := by
  classical
  intro bin hbin hgood
  by_cases heq : bin = runtime.currentBin
  · subst bin
    simp [cacheBad] at hgood
  · have hold : bin ∈ runtime.cached := (Finset.mem_insert.mp hbin).resolve_left heq
    have hbad : runtime.bad bin = none := by simpa only [cacheBad, Function.update_of_ne heq] using hgood
    exact Or.inl ⟨hold, hbad⟩

theorem finishQuotas_goodCacheStep (m : ℕ) (runtime : State) : GoodCacheStep m runtime (finishQuotas m runtime) := by
  unfold finishQuotas
  split
  · exact cacheBad_goodCacheStep _ _ _
  · split
    · exact goodCacheStep_of_same rfl rfl
    · exact cacheBad_goodCacheStep _ _ _

theorem finishPermutation_goodCacheStep (m : ℕ) (runtime : State) (mark : ℝ)
    (hphase : runtime.phase = .permutation) : GoodCacheStep m runtime (finishPermutation m runtime mark) := by
  classical
  by_cases hgood : BinRevelation.Good runtime.poolRegistry m runtime.currentBin runtime.quotaMarks
  · simp only [finishPermutation, BinRevelation.evaluate, dif_pos hgood]
    intro bin hbin hbad
    by_cases heq : bin = runtime.currentBin
    · exact Or.inr ⟨hphase, heq.symm, hgood⟩
    · exact Or.inl ⟨(Finset.mem_insert.mp hbin).resolve_left heq,
        by simpa only [Function.update_of_ne heq] using hbad⟩
  · simp only [finishPermutation, BinRevelation.evaluate, dif_neg hgood]
    exact cacheBad_goodCacheStep _ _ _

theorem step_goodCacheStep (m horizon : ℕ) (runtime : State) (reply : QueryMachine.Reply) :
    GoodCacheStep m runtime (step m horizon runtime reply) := by
  cases hphase : runtime.phase <;> simp only [step, hphase]
  case quota =>
    cases hqueue : runtime.quotaQueue with
    | nil => exact finishQuotas_goodCacheStep _ _
    | cons key rest => exact goodCacheStep_of_same rfl rfl
  case permutation => exact finishPermutation_goodCacheStep _ _ _ hphase
  all_goals try simp only [finishSplit, checkLoads, checkAllocation, chooseMain, chooseInherited,
    selectRow, finishHeight, prepareSplit, prepareQuota, fail]
  all_goals repeat' ((try dsimp only); split)
  all_goals exact goodCacheStep_of_same rfl rfl

def GoodRevelation (m horizon : ℕ) (sample : AdaptiveQueries.Sample) (bin time : ℕ) : Prop :=
  (run m horizon time sample).phase = .permutation ∧
    (run m horizon time sample).currentBin = bin ∧
    BinRevelation.Good (run m horizon time sample).poolRegistry m
      (run m horizon time sample).currentBin (run m horizon time sample).quotaMarks

theorem run_good_cached_origin (m horizon time : ℕ) (sample : AdaptiveQueries.Sample)
    (bin : ℕ) (hbin : bin ∈ (run m horizon time sample).cached)
    (hgood : (run m horizon time sample).bad bin = none) :
    ∃ previous < time, GoodRevelation m horizon sample bin previous := by
  induction time with
  | zero => simp [run_zero, initial] at hbin
  | succ time ih =>
    have hstep : GoodCacheStep m (run m horizon time sample) (run m horizon (time + 1) sample) := by
      unfold run
      rw [QueryMachine.machineState_succ]
      exact step_goodCacheStep _ _ _ _
    rcases hstep bin hbin hgood with hold | hnew
    · obtain ⟨previous, hprevious, hreveal⟩ := ih hold.1 hold.2
      exact ⟨previous, Nat.lt_succ_of_lt hprevious, hreveal⟩
    · exact ⟨time, Nat.lt_succ_self time, hnew⟩

end

end TailPacking.ConstructionRuntime
