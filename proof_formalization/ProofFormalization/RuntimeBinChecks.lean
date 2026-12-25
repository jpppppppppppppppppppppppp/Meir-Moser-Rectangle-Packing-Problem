import ProofFormalization.RuntimeBadCertificates

/-! The actual permutation phase is reached only after both bin checks pass. -/

namespace TailPacking.ConstructionRuntime

noncomputable section

def PermutationPassed (m : ℕ) (runtime : State) : Prop :=
  runtime.phase = .permutation →
    inputFailure runtime.poolRegistry m runtime.currentBin = none ∧
      BinRevelation.Good runtime.poolRegistry m runtime.currentBin runtime.quotaMarks

theorem initial_permutationPassed (m : ℕ) : PermutationPassed m (initial m) := by
  simp [PermutationPassed, initial]

theorem permutationPassed_of_positive_rank (m : ℕ) (runtime : State)
    (hrank : 0 < phaseRank runtime.phase) : PermutationPassed m runtime := by
  intro hp
  simp [hp, phaseRank] at hrank

theorem finishQuotas_permutationPassed (m : ℕ) (runtime : State) : PermutationPassed m (finishQuotas m runtime) := by
  unfold finishQuotas
  split
  · simp [PermutationPassed, cacheBad]
  · rename_i hinput
    split
    · rename_i hgood
      exact fun _ => ⟨hinput, hgood⟩
    · simp [PermutationPassed, cacheBad]

theorem finishPermutation_permutationPassed (m : ℕ) (runtime : State) (mark : ℝ) :
    PermutationPassed m (finishPermutation m runtime mark) := by
  unfold finishPermutation
  split <;> simp [PermutationPassed, cacheBad]

theorem step_permutationPassed (m horizon : ℕ) (runtime : State) (reply : QueryMachine.Reply)
    (h : PermutationPassed m runtime) : PermutationPassed m (step m horizon runtime reply) := by
  cases hphase : runtime.phase <;> simp only [step, hphase]
  · split <;> simp [PermutationPassed]
  · cases hnext : RevealSchedule.nextDue m runtime.physical.cursor runtime.cached with
    | none => simp [PermutationPassed]
    | some bin => simp [PermutationPassed, prepareQuota]
  · cases hqueue : runtime.quotaQueue with
    | nil => exact finishQuotas_permutationPassed _ _
    | cons key rest => simp [PermutationPassed]
  · exact finishPermutation_permutationPassed _ _ _
  · exact permutationPassed_of_positive_rank m _ (lt_of_lt_of_le (by norm_num) (checkLoads_rank runtime))
  · cases hqueue : runtime.allocationQueue with
    | nil => apply permutationPassed_of_positive_rank; norm_num [phaseRank]
    | cons key rest =>
      have hrank := checkAllocation_rank m { runtime with allocationQueue := rest } key
      have hrank' : 2 ≤ phaseRank (checkAllocation m { runtime with allocationQueue := rest } key).phase := by
        simpa only [hphase, phaseRank] using hrank
      simpa only [hphase] using permutationPassed_of_positive_rank m
        (checkAllocation m { runtime with allocationQueue := rest } key)
        (lt_of_lt_of_le (by norm_num : 0 < 2) hrank')
  · exact permutationPassed_of_positive_rank m _ (lt_of_lt_of_le (by norm_num) (selectRow_rank m runtime))
  · exact permutationPassed_of_positive_rank m _ (lt_of_lt_of_le (by norm_num) (finishHeight_rank runtime _))
  · exact permutationPassed_of_positive_rank m _ (lt_of_lt_of_le (by norm_num) (prepareSplit_rank runtime))
  · exact permutationPassed_of_positive_rank m _ (lt_of_lt_of_le (by norm_num) (finishSplit_rank runtime _))
  · split <;> simp [PermutationPassed, fail]
  · exact h
  · exact h

theorem run_permutationPassed (m horizon time : ℕ) (sample : AdaptiveQueries.Sample) :
    PermutationPassed m (run m horizon time sample) := by
  induction time with
  | zero => exact initial_permutationPassed m
  | succ time ih =>
    unfold run
    rw [QueryMachine.machineState_succ]
    exact step_permutationPassed m horizon _ _ ih

end

end TailPacking.ConstructionRuntime
