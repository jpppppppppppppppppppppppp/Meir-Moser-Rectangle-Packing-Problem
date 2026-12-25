import ProofFormalization.RuntimeCertificateHistory

/-! Exact earlier command provenance for every actual cached bad certificate. -/

namespace TailPacking.ConstructionRuntime

open PackingState Scheduling

noncomputable section

def Failure.Random : Failure → Prop
  | .principalLoad _ | .endpointLoad _ | .binOccupancy _ | .binInput _ _ => True
  | _ => False

theorem inputFailure_some {registry : Registry} {m bin : ℕ} {reason : Failure}
    (h : inputFailure registry m bin = some reason) :
    ∃ index ∈ LabelLedger.indices m bin, reason = .binInput bin index ∧
      ((85 / 100 : ℝ) < registry.principalLoad index ∨ (1 / 100 : ℝ) < registry.endpointLoad index) := by
  classical
  unfold inputFailure at h
  dsimp only at h
  split at h
  · rename_i hbad
    have hm := Finset.mem_filter.mp (Finset.min'_mem _ hbad)
    refine ⟨_, hm.1, (Option.some.inj h).symm, ?_⟩
    simpa only [not_and_or, not_le] using hm.2
  · cases h

/-- The index in a failed bin input belongs to that bin; it is not identified
with the physical cursor at which the cached certificate is later used. -/
def BadCertificate (m : ℕ) (runtime : State) (bin : ℕ) (reason : Failure) : Prop :=
  runtime.currentBin = bin ∧
    ((runtime.phase = .quota ∧ runtime.quotaQueue = [] ∧
        inputFailure runtime.poolRegistry m bin = some reason) ∨
      (((runtime.phase = .quota ∧ runtime.quotaQueue = [] ∧
          inputFailure runtime.poolRegistry m bin = none) ∨ runtime.phase = .permutation) ∧
        reason = .binOccupancy bin ∧
        ¬ BinRevelation.Good runtime.poolRegistry m bin runtime.quotaMarks))

theorem BadCertificate.random {m : ℕ} {runtime : State} {bin : ℕ} {reason : Failure}
    (h : BadCertificate m runtime bin reason) : reason.Random := by
  rcases h.2 with hinput | hoccupancy
  · obtain ⟨index, _, rfl, _⟩ := inputFailure_some hinput.2.2
    trivial
  · rw [hoccupancy.2.1]
    trivial

def BadCacheStep (m : ℕ) (before after : State) : Prop :=
  ∀ bin reason, after.bad bin = some reason →
    before.bad bin = some reason ∨ BadCertificate m before bin reason

theorem badCacheStep_of_same {m : ℕ} {before after : State}
    (hbad : after.bad = before.bad) : BadCacheStep m before after := by
  intro bin reason h
  exact Or.inl (by simpa only [hbad] using h)

theorem cacheBad_badCacheStep {m : ℕ} {runtime : State} {reason : Failure}
    (h : BadCertificate m runtime runtime.currentBin reason) : BadCacheStep m runtime (cacheBad runtime reason) := by
  classical
  intro bin other hbad
  by_cases heq : bin = runtime.currentBin
  · subst bin
    have he : reason = other := by simpa [cacheBad] using hbad
    exact Or.inr (he ▸ h)
  · exact Or.inl (by simpa only [cacheBad, Function.update_of_ne heq] using hbad)

theorem finishQuotas_badCacheStep (m : ℕ) (runtime : State)
    (hp : runtime.phase = .quota) (hq : runtime.quotaQueue = []) :
    BadCacheStep m runtime (finishQuotas m runtime) := by
  classical
  unfold finishQuotas
  split
  · rename_i reason hinput
    exact cacheBad_badCacheStep ⟨rfl, Or.inl ⟨hp, hq, hinput⟩⟩
  · rename_i hnone
    split
    · exact badCacheStep_of_same rfl
    · rename_i hbad
      exact cacheBad_badCacheStep ⟨rfl, Or.inr ⟨Or.inl ⟨hp, hq, hnone⟩, rfl, hbad⟩⟩

theorem finishPermutation_badCacheStep (m : ℕ) (runtime : State) (mark : ℝ)
    (hp : runtime.phase = .permutation) : BadCacheStep m runtime (finishPermutation m runtime mark) := by
  classical
  by_cases hgood : BinRevelation.Good runtime.poolRegistry m runtime.currentBin runtime.quotaMarks
  · simp only [finishPermutation, BinRevelation.evaluate, dif_pos hgood]
    intro bin reason hbad
    by_cases heq : bin = runtime.currentBin
    · subst bin
      simp at hbad
    · exact Or.inl (by simpa only [Function.update_of_ne heq] using hbad)
  · simp only [finishPermutation, BinRevelation.evaluate, dif_neg hgood]
    exact cacheBad_badCacheStep ⟨rfl, Or.inr ⟨Or.inr hp, rfl, hgood⟩⟩

theorem step_badCacheStep (m horizon : ℕ) (runtime : State) (reply : QueryMachine.Reply) :
    BadCacheStep m runtime (step m horizon runtime reply) := by
  cases hphase : runtime.phase <;> simp only [step, hphase]
  case quota =>
    cases hqueue : runtime.quotaQueue with
    | nil => exact finishQuotas_badCacheStep m runtime hphase hqueue
    | cons key rest => exact badCacheStep_of_same rfl
  case permutation => exact finishPermutation_badCacheStep _ _ _ hphase
  all_goals try simp only [finishSplit, checkLoads, checkAllocation, chooseMain, chooseInherited,
    selectRow, finishHeight, prepareSplit, prepareQuota, fail]
  all_goals repeat' split
  all_goals exact badCacheStep_of_same rfl

theorem run_bad_cached_origin (m horizon time : ℕ) (sample : AdaptiveQueries.Sample)
    (bin : ℕ) (reason : Failure) (hbad : (run m horizon time sample).bad bin = some reason) :
    ∃ previous < time, BadCertificate m (run m horizon previous sample) bin reason := by
  induction time with
  | zero => simp [run_zero, initial] at hbad
  | succ time ih =>
    have hstep : BadCacheStep m (run m horizon time sample) (run m horizon (time + 1) sample) := by
      unfold run
      rw [QueryMachine.machineState_succ]
      exact step_badCacheStep _ _ _ _
    rcases hstep bin reason hbad with hold | hnew
    · obtain ⟨previous, hprevious, horigin⟩ := ih hold
      exact ⟨previous, Nat.lt_succ_of_lt hprevious, horigin⟩
    · exact ⟨time, Nat.lt_succ_self time, hnew⟩

theorem run_bad_random (m horizon time : ℕ) (sample : AdaptiveQueries.Sample)
    (bin : ℕ) (reason : Failure) (hbad : (run m horizon time sample).bad bin = some reason) : reason.Random := by
  obtain ⟨_, _, horigin⟩ := run_bad_cached_origin m horizon time sample bin reason hbad
  exact horigin.random

theorem requiredBinFailure_some_cached {runtime : State} {bins : Finset ℕ}
    (hcached : bins ⊆ runtime.cached) {reason : Failure}
    (hfailure : requiredBinFailure runtime bins = some reason) :
    ∃ bin ∈ bins, runtime.bad bin = some reason := by
  classical
  unfold requiredBinFailure at hfailure
  dsimp only at hfailure
  split at hfailure
  · rename_i hbad
    have hm := Finset.mem_filter.mp (Finset.min'_mem _ hbad)
    have hb := hm.2.resolve_left (not_not.mpr (hcached hm.1))
    cases he : runtime.bad ((bins.filter _).min' hbad) with
    | none => simp [he] at hb
    | some bad =>
      simp only [he, Option.getD_some, Option.some.injEq] at hfailure
      exact ⟨_, hm.1, hfailure ▸ he⟩
  · cases hfailure

end

end TailPacking.ConstructionRuntime
