import ProofFormalization.RuntimeFailureClassification

/-! The actual successful terminal state yields all requested finite tiles. -/

namespace TailPacking.ConstructionRuntime

open PackingState RuntimeGeometry

noncomputable section

def SuccessBeyond (horizon : ℕ) (runtime : State) : Prop :=
  runtime.phase = .success → horizon < runtime.physical.cursor

theorem step_successBeyond (m horizon : ℕ) (runtime : State) (reply : QueryMachine.Reply)
    (h : SuccessBeyond horizon runtime) : SuccessBeyond horizon (step m horizon runtime reply) := by
  intro hsuccess
  cases hphase : runtime.phase <;> simp only [step, hphase] at hsuccess ⊢
  case prepare =>
    split at hsuccess
    · rename_i hbeyond
      simpa only [if_pos hbeyond] using hbeyond
    · cases hsuccess
  case success => exact h hphase
  all_goals try simp only [finishQuotas, finishPermutation, cacheBad, checkLoads, checkAllocation, chooseMain,
    chooseInherited, selectRow, finishHeight, prepareSplit, finishSplit, prepareQuota, fail] at hsuccess
  all_goals repeat' split at hsuccess
  all_goals cases hsuccess

theorem run_success_beyond (m horizon time : ℕ) (sample : AdaptiveQueries.Sample) :
    SuccessBeyond horizon (run m horizon time sample) := by
  induction time with
  | zero => intro h; cases h
  | succ time ih =>
    unfold run
    rw [QueryMachine.machineState_succ]
    exact step_successBeyond m horizon _ _ ih

theorem run_success_finitePacking {m : ℕ} (hm : 1 ≤ m) (horizon time : ℕ)
    (sample : AdaptiveQueries.Sample)
    (core : (run m horizon time sample).physical.Core m)
    (hsuccess : (run m horizon time sample).phase = .success) :
    ∃ placement, FinitePacking m horizon (tailSide m) placement := by
  have hbeyond := run_success_beyond m horizon time sample hsuccess
  apply PackingState.State.placed_prefix_is_finitePacking core.partition m horizon hm
  intro index hfirst hlast
  exact core.placed_prefix index hfirst (lt_of_le_of_lt hlast hbeyond)

/-- For every sample the actual finite-horizon program either produces a
packing or stops with one of the explicitly traced random obstructions. -/
theorem eventually_run_terminal_packing_or_origin (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 7 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ horizon sample,
      ∃ time : ℕ,
        ((run m horizon time sample).phase = .success ∧
          ∃ placement, FinitePacking m horizon (tailSide m) placement) ∨
        (∃ reason, (run m horizon time sample).phase = .failure reason ∧
          ∃ previous < time, FailureOrigin m (run m horizon previous sample) reason) := by
  obtain ⟨b, _, hinvariant⟩ := eventually_run_invariant a ha haUpper
  obtain ⟨c, hc, horigin⟩ := eventually_run_failure_origin a ha haUpper
  refine ⟨max b c, hc.trans (le_max_right _ _), ?_⟩
  intro m hm horizon sample
  have hbm : b ≤ m := (le_max_left _ _).trans hm
  have hcm : c ≤ m := (le_max_right _ _).trans hm
  have hm1 : 1 ≤ m := by omega
  obtain ⟨time, hterminal⟩ := run_terminates hm1 horizon sample
  refine ⟨time, ?_⟩
  rcases hterminal with hsuccess | ⟨reason, hfailure⟩
  · obtain ⟨invariant⟩ := hinvariant m hbm horizon time sample
    exact Or.inl ⟨hsuccess, run_success_finitePacking hm1 horizon time sample invariant.certificate.core hsuccess⟩
  · exact Or.inr ⟨reason, hfailure, horigin m hcm horizon time sample reason hfailure⟩

/-- A deterministic implication for the later probability argument. The
absence of actual traced obstructions is stated explicitly, not postulated as
a field of the construction or claimed here to have positive probability. -/
theorem eventually_finitePacking_of_no_origin (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 7 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ horizon sample,
      (∀ time reason, ¬ FailureOrigin m (run m horizon time sample) reason) →
      ∃ placement, FinitePacking m horizon (tailSide m) placement := by
  obtain ⟨m₀, hm₀, houtcome⟩ := eventually_run_terminal_packing_or_origin a ha haUpper
  refine ⟨m₀, hm₀, ?_⟩
  intro m hm horizon sample hsafe
  obtain ⟨time, hsuccess | ⟨reason, _, previous, _, horigin⟩⟩ := houtcome m hm horizon sample
  · exact hsuccess.2
  · exact False.elim (hsafe previous reason horigin)

end

end TailPacking.ConstructionRuntime
