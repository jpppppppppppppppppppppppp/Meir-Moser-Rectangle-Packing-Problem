import ProofFormalization.RuntimeInvariant
import ProofFormalization.RuntimePrincipalExecution

/-! Unconditional actual-run form of the exact principal-load decomposition. -/

namespace TailPacking.PrincipalLedger

noncomputable section

theorem eventually_run_principalLoad_decomposition (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ horizon time sample,
      ∃ entries, Trace m (ConstructionRuntime.run m horizon time sample).physical entries ∧
        SourcesExact (ConstructionRuntime.run m horizon time sample).physical ∧
        ∀ N : ℕ, (ConstructionRuntime.run m horizon time sample).physical.registry.principalLoad N =
          inheritedEntriesLoad entries N + mainEntriesLoad entries N := by
  obtain ⟨b, hb, hinvariant⟩ := RuntimeGeometry.eventually_run_invariant a ha haUpper
  refine ⟨max b AutomaticJobCreation.threshold, hb.trans (le_max_left _ _), ?_⟩
  intro m hm horizon time sample
  have hbm : b ≤ m := (le_max_left _ _).trans hm
  have hauto : AutomaticJobCreation.threshold ≤ m := (le_max_right _ _).trans hm
  apply run_principalLoad_decomposition (a := a) horizon time sample ?_ hauto ?_
  · intro j _
    obtain ⟨invariant⟩ := hinvariant m hbm horizon j sample
    exact invariant.certificate.core
  · intro j _ hphase row hrow
    obtain ⟨invariant⟩ := hinvariant m hbm horizon j sample
    obtain ⟨actual, hactual, ready⟩ := invariant.readiness.cut (Or.inr hphase)
    have heq := Option.some.inj (hactual.symm.trans hrow)
    exact heq ▸ ready

end

end TailPacking.PrincipalLedger
