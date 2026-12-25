import ProofFormalization.RuntimeBinFreezeCases
import ProofFormalization.RuntimeBinPersistence

/-! A single-bin capacity tail for the actual adaptive runtime at every query time. -/
namespace TailPacking.RuntimeBinProbability

open Set MeasureTheory ProbabilityTheory PackingState Scheduling ConstructionRuntime

noncomputable section
set_option maxHeartbeats 800000
attribute [local irreducible] Bins.binStart Bins.binLength
local instance everBinPermutationMeasurableSpace (size : ℕ) : MeasurableSpace (Equiv.Perm (Fin size)) := ⊤

theorem binFreezeTime_le_revealTime (start : ℕ) : binFreezeTime start ≤ CausalBounds.revealTime start := by
  apply Nat.floor_mono
  have hs : (0 : ℝ) ≤ start := Nat.cast_nonneg start
  linarith

/-- A good-input overflow of an already due bin, at any internal query count,
is contained in the one event formed at that bin's first physical freeze. -/
theorem eventually_actual_overflow_subset_frozen :
    ∃ origin₀ : ℕ, 1 ≤ origin₀ ∧ ∀ origin, origin₀ ≤ origin → ∀ horizon bin,
      {sample | ∃ time,
        CausalBounds.revealTime (Bins.binStart origin bin) ≤ (run origin horizon time sample).physical.cursor ∧
        inputFailure (run origin horizon time sample).physical.registry origin bin = none ∧
        (9 / 10 : ℝ) * Bins.binLength (Bins.binStart origin bin) ≤
          (BinRevelation.occupancy (run origin horizon time sample).physical.registry origin bin
            (sampleQuotaMark sample) : ℝ)} ⊆
      ⋃ c : FreezeCase,
        ((AdaptiveQueries.history (QueryMachine.policy (decision origin horizon)) c.1) ⁻¹'
          freezeEvent origin horizon bin c) ∩
        ((fun sample => (AdaptiveQueries.history (QueryMachine.policy (decision origin horizon)) c.1 sample,
          PoolSampling.sourceRandomness (QueryMachine.businessKey ∘ keys c.2) emptySizes sample)) ⁻¹'
            badSection origin horizon bin c) := by
  obtain ⟨origin₀, ho, hfreeze⟩ := eventually_runtime_bin_freeze
  refine ⟨origin₀, ho, ?_⟩
  intro origin horigin horizon bin sample hs
  obtain ⟨time, hdue, hinput, hoverflow⟩ := hs
  have hreaches : binFreezeTime (Bins.binStart origin bin) ≤
      historyCursor origin horizon time
        (AdaptiveQueries.history (QueryMachine.policy (decision origin horizon)) time sample) :=
    (binFreezeTime_le_revealTime _).trans hdue
  obtain ⟨first, horder, hfirst⟩ := SourceFreeze.exists_firstReached_of_reaches
    (QueryMachine.policy (decision origin horizon)) (historyCursor origin horizon)
    (binFreezeTime (Bins.binStart origin bin)) time sample hreaches
  let pool := BinRevelation.pool (run origin horizon first sample).physical.registry origin bin
  have hfrozen := (hfreeze origin horigin horizon first sample bin).1 time horder hfirst.1
  have hpersist := run_registry_persists origin horizon sample horder
  have hinputFirst := inputFailure_none_of_persists hpersist origin bin hinput
  have hquota := occupancy_eq_of_frozen_pool hpersist origin bin hfrozen (sampleQuotaMark sample)
  apply Set.mem_iUnion.mpr
  refine ⟨(first, pool), ⟨hfirst, rfl⟩, ?_⟩
  change inputFailure (run origin horizon first sample).physical.registry origin bin = none ∧ _
  refine ⟨hinputFirst, ?_⟩
  change (9 / 10 : ℝ) * Bins.binLength (Bins.binStart origin bin) ≤
    quotaTotal pool (run origin horizon first sample).physical.registry origin bin
      (PoolSampling.sourceRandomness (QueryMachine.businessKey ∘ keys pool) emptySizes sample).1
  rw [quotaTotal_sourceRandomness pool _ origin bin rfl sample]
  rw [hquota] at hoverflow
  exact hoverflow

/-- The original Bernstein bin exponent holds on the actual countable product
space and uniformly over every internal query count, with no time-union factor.
Input validity is tested by the literal program predicate inside the event. -/
theorem eventually_actual_bin_ever_upper_tail :
    ∃ origin₀ : ℕ, 1 ≤ origin₀ ∧ ∀ origin, origin₀ ≤ origin → ∀ horizon bin,
      AdaptiveQueries.sampleLaw.real {sample | ∃ time,
        CausalBounds.revealTime (Bins.binStart origin bin) ≤ (run origin horizon time sample).physical.cursor ∧
        inputFailure (run origin horizon time sample).physical.registry origin bin = none ∧
        (9 / 10 : ℝ) * Bins.binLength (Bins.binStart origin bin) ≤
          (BinRevelation.occupancy (run origin horizon time sample).physical.registry origin bin
            (sampleQuotaMark sample) : ℝ)} ≤
        Real.exp (-actualBinRate * (Bins.binStart origin bin : ℝ) ^ (11 / 20 : ℝ)) := by
  obtain ⟨s, hs, hsubset⟩ := eventually_actual_overflow_subset_frozen
  obtain ⟨p, hp, hprobability⟩ := eventually_frozen_bin_bad_probability
  refine ⟨max s p, hs.trans (le_max_left _ _), ?_⟩
  intro origin ho horizon bin
  have hle := (measure_mono (hsubset origin ((le_max_left _ _).trans ho) horizon bin)).trans
    (hprobability origin ((le_max_right _ _).trans ho) horizon bin)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using hreal

end
end TailPacking.RuntimeBinProbability
