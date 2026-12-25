import ProofFormalization.RuntimeObstructions
import ProofFormalization.StretchedTail

/-! The last probability reduction retains the principal estimate as an
explicit, separately identified input until its actual runtime proof is supplied. -/
namespace TailPacking.RuntimeObstructions

open Set MeasureTheory ProbabilityTheory PackingState Scheduling ConstructionRuntime
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 800000
attribute [local irreducible] Bins.binStart Bins.binLength

theorem anyObstruction_subset_shifted_union (origin horizon : ℕ) :
    anyObstruction origin horizon ⊆
      (⋃ offset, endpointEvent origin horizon (offset + origin)) ∪
      (⋃ bin, binEvent origin horizon bin) ∪
      (⋃ offset, reducedPrincipal origin horizon (offset + origin)) := by
  intro sample hs
  rcases anyObstruction_subset_union origin horizon hs with (he | hb) | hp
  · obtain ⟨index, hindex, hi⟩ := he
    exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨index - origin, by simpa only [Nat.sub_add_cancel hindex] using hi⟩))
  · obtain ⟨bin, hb⟩ := hb
    exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨bin, hb⟩))
  · obtain ⟨index, hi⟩ := Set.mem_iUnion.mp hp
    have hindex := hi.1.1
    exact Or.inr (Set.mem_iUnion.mpr ⟨index - origin, by simpa only [Nat.sub_add_cancel hindex] using hi⟩)

/-- Countable subadditivity is used only over the actual tested indices and
bins. The least-principal reduction was proved as a deterministic inclusion. -/
theorem obstruction_probability_le_tails (origin horizon : ℕ)
    (principalBudget endpointBudget binBudget : ℕ → ℝ≥0∞)
    (hp : ∀ index, origin ≤ index →
      AdaptiveQueries.sampleLaw (reducedPrincipal origin horizon index) ≤ principalBudget index)
    (he : ∀ index, origin ≤ index →
      AdaptiveQueries.sampleLaw (endpointEvent origin horizon index) ≤ endpointBudget index)
    (hb : ∀ bin, AdaptiveQueries.sampleLaw (binEvent origin horizon bin) ≤ binBudget (bin + origin)) :
    AdaptiveQueries.sampleLaw (anyObstruction origin horizon) ≤
      (∑' offset, endpointBudget (offset + origin)) +
      (∑' offset, binBudget (offset + origin)) +
      (∑' offset, principalBudget (offset + origin)) := by
  calc
    _ ≤ AdaptiveQueries.sampleLaw (((⋃ offset, endpointEvent origin horizon (offset + origin)) ∪
        (⋃ bin, binEvent origin horizon bin)) ∪
        (⋃ offset, reducedPrincipal origin horizon (offset + origin))) :=
      measure_mono (anyObstruction_subset_shifted_union origin horizon)
    _ ≤ (AdaptiveQueries.sampleLaw (⋃ offset, endpointEvent origin horizon (offset + origin)) +
        AdaptiveQueries.sampleLaw (⋃ bin, binEvent origin horizon bin)) +
        AdaptiveQueries.sampleLaw (⋃ offset, reducedPrincipal origin horizon (offset + origin)) :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ((∑' offset, AdaptiveQueries.sampleLaw (endpointEvent origin horizon (offset + origin))) +
        ∑' bin, AdaptiveQueries.sampleLaw (binEvent origin horizon bin)) +
        ∑' offset, AdaptiveQueries.sampleLaw (reducedPrincipal origin horizon (offset + origin)) :=
      add_le_add (add_le_add (measure_iUnion_le _) (measure_iUnion_le _)) (measure_iUnion_le _)
    _ ≤ _ := add_le_add (add_le_add
      (ENNReal.tsum_le_tsum (fun offset => he _ (Nat.le_add_left _ _)))
      (ENNReal.tsum_le_tsum hb))
      (ENNReal.tsum_le_tsum (fun offset => hp _ (Nat.le_add_left _ _)))

/-- The endpoint and bin budgets are discharged using actual runtime theorems.
The bin starts satisfy `origin + bin ≤ binStart`, which permits domination by
a tail over all natural tested positions without an extra bin-count factor. -/
theorem eventually_endpoint_bin_budgets :
    ∃ origin₀ : ℕ, 1 ≤ origin₀ ∧ ∀ origin, origin₀ ≤ origin → ∀ horizon,
      (∀ index, origin ≤ index → AdaptiveQueries.sampleLaw (endpointEvent origin horizon index) ≤
        StretchedTail.budget 1 RuntimeEndpoints.endpointTailConstant (11 / 20) index) ∧
      (∀ bin, AdaptiveQueries.sampleLaw (binEvent origin horizon bin) ≤
        StretchedTail.budget 1 actualBinRate (11 / 20) (bin + origin)) := by
  obtain ⟨e, n, he, hendpoint⟩ := RuntimeEndpoints.eventually_actual_endpoint_ever_upper_tail
    (1 / 10) (by norm_num) (by norm_num)
  obtain ⟨b, hb, hbin⟩ := RuntimeBinProbability.eventually_actual_bin_ever_upper_tail
  refine ⟨max e (max n b), he.trans (le_max_left _ _), ?_⟩
  intro origin ho horizon
  have hoe : e ≤ origin := (le_max_left _ _).trans ho
  have hon : n ≤ origin := (le_max_left _ _).trans ((le_max_right _ _).trans ho)
  have hob : b ≤ origin := (le_max_right _ _).trans ((le_max_right _ _).trans ho)
  have ho1 : 1 ≤ origin := he.trans hoe
  constructor
  · intro index hindex
    have h := ENNReal.ofReal_le_ofReal (hendpoint origin hoe index (hon.trans hindex) horizon)
    rw [ofReal_measureReal] at h
    simpa only [StretchedTail.budget, one_mul] using h
  · intro bin
    have h := ENNReal.ofReal_le_ofReal (hbin origin hob horizon bin)
    rw [ofReal_measureReal] at h
    have hfirst : AdaptiveQueries.sampleLaw (binEvent origin horizon bin) ≤
        StretchedTail.budget 1 actualBinRate (11 / 20) (Bins.binStart origin bin) := by
      simpa only [StretchedTail.budget, one_mul] using h
    apply hfirst.trans
    apply StretchedTail.budget_antitone (by norm_num) actualBinRate_pos.le (by norm_num)
    simpa only [Nat.add_comm] using Bins.binStart_lower origin ho1 bin

end
end TailPacking.RuntimeObstructions
