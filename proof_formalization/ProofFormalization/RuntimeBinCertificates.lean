import ProofFormalization.RuntimeBinProbability
import ProofFormalization.RuntimeBinChecks

/-! The probability bound applies to literal cached occupancy failures. -/
namespace TailPacking.ConstructionRuntime

open Set MeasureTheory PackingState Scheduling

noncomputable section
set_option maxHeartbeats 800000
attribute [local irreducible] Bins.binStart Bins.binLength

theorem badCertificate_binOccupancy_actual {origin : ℕ} (ho : 1 ≤ origin)
    (horizon time : ℕ) (sample : AdaptiveQueries.Sample) (bin : ℕ)
    (hcert : BadCertificate origin (run origin horizon time sample) bin (.binOccupancy bin)) :
    CausalBounds.revealTime (Bins.binStart origin bin) ≤ (run origin horizon time sample).physical.cursor ∧
      inputFailure (run origin horizon time sample).physical.registry origin bin = none ∧
      (9 / 10 : ℝ) * Bins.binLength (Bins.binStart origin bin) ≤
        (BinRevelation.occupancy (run origin horizon time sample).physical.registry origin bin
          (sampleQuotaMark sample) : ℝ) := by
  rcases hcert.2 with hinput | hoccupancy
  · obtain ⟨_, _, heq, _⟩ := inputFailure_some hinput.2.2
    cases heq
  · rcases hoccupancy.1 with hquota | hperm
    · have hwork := run_binWork ho horizon time sample (Or.inl hquota.1)
      rw [hcert.1] at hwork
      have hmarks := run_quotaMarks_complete (Or.inr ⟨hquota.1, hquota.2.1⟩)
      rw [hcert.1] at hmarks
      have hsum : BinRevelation.occupancy (run origin horizon time sample).poolRegistry origin bin
          (run origin horizon time sample).quotaMarks =
          BinRevelation.occupancy (run origin horizon time sample).poolRegistry origin bin
            (sampleQuotaMark sample) := by
        unfold BinRevelation.occupancy
        apply Finset.sum_congr rfl
        intro key hkey
        unfold BinRevelation.quota
        rw [hmarks key hkey]
      have hoverflow : (9 / 10 : ℝ) * Bins.binLength (Bins.binStart origin bin) <
          (BinRevelation.occupancy (run origin horizon time sample).poolRegistry origin bin
            (run origin horizon time sample).quotaMarks : ℝ) := lt_of_not_ge hoccupancy.2.2
      rw [hsum, hwork.2.1] at hoverflow
      refine ⟨hwork.1, ?_, hoverflow.le⟩
      simpa only [hwork.2.1] using hquota.2.2
    · have hgood := (run_permutationPassed origin horizon time sample hperm).2
      rw [hcert.1] at hgood
      exact (hoccupancy.2.2 hgood).elim

theorem cached_binOccupancy_actual_origin {origin : ℕ} (ho : 1 ≤ origin)
    (horizon time : ℕ) (sample : AdaptiveQueries.Sample) (bin : ℕ)
    (hbad : (run origin horizon time sample).bad bin = some (.binOccupancy bin)) :
    ∃ previous,
      CausalBounds.revealTime (Bins.binStart origin bin) ≤ (run origin horizon previous sample).physical.cursor ∧
      inputFailure (run origin horizon previous sample).physical.registry origin bin = none ∧
      (9 / 10 : ℝ) * Bins.binLength (Bins.binStart origin bin) ≤
        (BinRevelation.occupancy (run origin horizon previous sample).physical.registry origin bin
          (sampleQuotaMark sample) : ℝ) := by
  obtain ⟨previous, _, hcert⟩ := run_bad_cached_origin origin horizon time sample bin (.binOccupancy bin) hbad
  exact ⟨previous, badCertificate_binOccupancy_actual ho horizon previous sample bin hcert⟩

/-- The actual cache ever contains this bin's occupancy failure with at most
the original Bernstein bound, independently of internal query counts. -/
theorem eventually_actual_cached_bin_occupancy_tail :
    ∃ origin₀ : ℕ, 1 ≤ origin₀ ∧ ∀ origin, origin₀ ≤ origin → ∀ horizon bin,
      AdaptiveQueries.sampleLaw.real {sample | ∃ time,
        (run origin horizon time sample).bad bin = some (.binOccupancy bin)} ≤
        Real.exp (-actualBinRate * (Bins.binStart origin bin : ℝ) ^ (11 / 20 : ℝ)) := by
  obtain ⟨origin₀, ho, htail⟩ := RuntimeBinProbability.eventually_actual_bin_ever_upper_tail
  refine ⟨origin₀, ho, ?_⟩
  intro origin horigin horizon bin
  have hsubset : {sample | ∃ time, (run origin horizon time sample).bad bin = some (.binOccupancy bin)} ⊆
      {sample | ∃ time,
        CausalBounds.revealTime (Bins.binStart origin bin) ≤ (run origin horizon time sample).physical.cursor ∧
        inputFailure (run origin horizon time sample).physical.registry origin bin = none ∧
        (9 / 10 : ℝ) * Bins.binLength (Bins.binStart origin bin) ≤
          (BinRevelation.occupancy (run origin horizon time sample).physical.registry origin bin
            (sampleQuotaMark sample) : ℝ)} := by
    rintro sample ⟨time, hbad⟩
    exact cached_binOccupancy_actual_origin (ho.trans horigin) horizon time sample bin hbad
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsubset)).trans (htail origin horigin horizon bin)

end
end TailPacking.ConstructionRuntime
