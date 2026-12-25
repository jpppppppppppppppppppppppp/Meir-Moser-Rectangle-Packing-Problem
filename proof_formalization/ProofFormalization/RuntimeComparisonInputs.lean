import ProofFormalization.RuntimeObstructions
import ProofFormalization.SourceRegion

/-! The actual source comparison band lies strictly below the target index. -/
namespace TailPacking.RuntimeObstructions

open Set PackingState Scheduling ConstructionRuntime

noncomputable section

theorem comparison_index_upper {scale : ℝ} (hscale : 0 ≤ scale) {index : ℕ}
    (hindex : index ∈ ActualSourcePool.comparisonPositions scale) : (index : ℝ) ≤ 2 * scale := by
  have hrange := Finset.mem_range.mp (Finset.mem_filter.mp hindex).1
  have hfloor : index ≤ ⌊2 * scale⌋₊ := by omega
  exact (show (index : ℝ) ≤ (⌊2 * scale⌋₊ : ℝ) by exact_mod_cast hfloor).trans (Nat.floor_le (by positivity))

theorem eventually_comparison_indices_earlier :
    ∃ target₀ : ℕ, 1 ≤ target₀ ∧ ∀ target, target₀ ≤ target → ∀ index,
      index ∈ ActualSourcePool.comparisonPositions ((target : ℝ) ^ (4 / 5 : ℝ)) → index < target := by
  obtain ⟨target₀, ht, hsmall⟩ := CausalBounds.eventually_sublinear_with_rounding
    2 (4 / 5 : ℝ) (by norm_num) (epsilon := 1) (by norm_num)
  refine ⟨target₀, ht, ?_⟩
  intro target htarget index hindex
  have hi := comparison_index_upper (Real.rpow_nonneg (Nat.cast_nonneg target) _) hindex
  have hs := hsmall target htarget
  have hlt : (index : ℝ) < target := by linarith
  exact_mod_cast hlt

/-- This directly supplies the concrete comparison predicate needed by the
source-pool mean theorem, from the least-principal event. -/
theorem eventually_reducedPrincipal_comparison_inputs :
    ∃ origin₀ target₀ : ℕ, 1 ≤ origin₀ ∧ 1 ≤ target₀ ∧ ∀ origin, origin₀ ≤ origin →
      ∀ horizon target sample, target₀ ≤ target → sample ∈ reducedPrincipal origin horizon target →
        ∀ index ∈ ActualSourcePool.comparisonPositions ((target : ℝ) ^ (4 / 5 : ℝ)), ∀ time,
          (run origin horizon time sample).physical.registry.principalLoad index ≤ (85 / 100 : ℝ) ∧
          (run origin horizon time sample).physical.registry.endpointLoad index ≤ (1 / 100 : ℝ) := by
  obtain ⟨origin₀, ho, hinputs⟩ := eventually_reducedPrincipal_earlier_inputs
  obtain ⟨target₀, ht, hearlier⟩ := eventually_comparison_indices_earlier
  refine ⟨origin₀, target₀, ho, ht, ?_⟩
  intro origin horigin horizon target sample htarget hs index hi time
  exact hinputs origin horigin horizon target sample hs index (hearlier target htarget index hi) time

end
end TailPacking.RuntimeObstructions
