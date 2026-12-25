import ProofFormalization.RuntimeEndpointTrace

/-! The paper's endpoint failure estimate for the actual total construction program. -/
namespace TailPacking.RuntimeEndpoints

open Set MeasureTheory ProbabilityTheory PackingState Scheduling ConstructionRuntime RuntimeGeometry

noncomputable section
set_option maxHeartbeats 800000

/-- The remaining positive margin after the actual forest mean budget. -/
def endpointDeviation : ℝ := (1 / 100 : ℝ) - 21 * (Reservoir.endpointBudget / 2)

def endpointTailConstant : ℝ := endpointDeviation ^ 2 /
  (3840 * (21 * (Reservoir.endpointBudget / 2) + endpointDeviation / 3))

theorem endpointDeviation_pos : 0 < endpointDeviation := by norm_num [endpointDeviation, Reservoir.endpointBudget]

theorem endpointTailConstant_pos : 0 < endpointTailConstant := by
  norm_num [endpointTailConstant, endpointDeviation, Reservoir.endpointBudget]

/-- This theorem concerns the real registry at every finite query time. No independent-mark,
row-readiness, successful-run or cumulative-budget premise remains. -/
theorem eventually_actual_endpoint_upper_tail (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ origin₀ N₀ : ℕ, 1 ≤ origin₀ ∧ ∀ origin ≥ origin₀, ∀ N ≥ N₀, ∀ horizon time,
      AdaptiveQueries.sampleLaw.real {sample |
        (1 / 100 : ℝ) ≤ (run origin horizon time sample).physical.registry.endpointLoad N} ≤
      Real.exp (-endpointTailConstant * (N : ℝ) ^ (11 / 20 : ℝ)) := by
  obtain ⟨origin₀, horigin₀, hdata⟩ := eventually_endpoint_run_data a ha haUpper
  obtain ⟨N₀, htail⟩ := Endpoints.eventually_adaptive_endpoint_upper_tail
  refine ⟨origin₀, N₀, horigin₀, ?_⟩
  intro origin horigin N hN horizon time
  have hgeom : ∀ j < time, ∀ sample,
      0 ≤ heightAt origin horizon j sample ∧ 0 < endpointAt origin horizon j sample ∧
      (1 / 8 : ℝ) * (heightAt origin horizon j sample) ^ (5 / 4 : ℝ) ≤ endpointAt origin horizon j sample :=
    fun j _ sample => (hdata origin horigin horizon time sample).2.1 j
  have hbudget : ∀ᵐ sample ∂AdaptiveQueries.sampleLaw,
      (∑ j ∈ Finset.range time, heightAt origin horizon j sample) ≤ Reservoir.endpointBudget / 2 :=
    Filter.Eventually.of_forall (fun sample => (hdata origin horigin horizon time sample).1)
  have ht := htail N hN AdaptiveQueries.sampleLaw (queryFiltration origin horizon)
    (heightAt origin horizon) (endpointAt origin horizon) (nextSplitMark origin horizon) time
    (Reservoir.endpointBudget / 2) endpointDeviation (by norm_num [Reservoir.endpointBudget]) endpointDeviation_pos
    (fun j _ => heightAt_predictable origin horizon j)
    (fun j _ => endpointAt_predictable origin horizon j)
    (fun j _ => nextSplitMark_adapted origin horizon j)
    (fun j _ => (nextSplitMark_law_indep origin horizon j).2)
    (fun j _ => (nextSplitMark_law_indep origin horizon j).1) hgeom hbudget
  have hsum : (fun sample => (run origin horizon time sample).physical.registry.endpointLoad N) =ᵐ[AdaptiveQueries.sampleLaw]
      (fun sample => ∑ j ∈ Finset.range time, freshLoadAt origin horizon N j sample) := by
    have hall : ∀ᵐ sample ∂AdaptiveQueries.sampleLaw, ∀ j,
        actualLoadAt origin horizon N j sample = freshLoadAt origin horizon N j sample :=
      ae_all_iff.mpr (actualLoadAt_eq_freshLoadAt_ae origin horizon N)
    filter_upwards [hall] with sample hs
    rw [(hdata origin horigin horizon time sample).2.2 N]
    exact Finset.sum_congr rfl (fun j _ => hs j)
  have hevents : {sample | (1 / 100 : ℝ) ≤ (run origin horizon time sample).physical.registry.endpointLoad N} ≤ᵐ[AdaptiveQueries.sampleLaw]
      {sample | 21 * (Reservoir.endpointBudget / 2) + endpointDeviation ≤
        ∑ j ∈ Finset.range time, freshLoadAt origin horizon N j sample} := by
    filter_upwards [hsum] with sample hs hfail
    change 21 * (Reservoir.endpointBudget / 2) + endpointDeviation ≤ _
    rw [show 21 * (Reservoir.endpointBudget / 2) + endpointDeviation = (1 / 100 : ℝ) by unfold endpointDeviation; ring, ← hs]
    exact hfail
  have hmeasure := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hevents)
  exact hmeasure.trans ht

/-- Persistence makes the endpoint failure events increase with query time. Thus
there is no extra union cost over an unbounded number of internal query steps. -/
theorem eventually_actual_endpoint_ever_upper_tail (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ origin₀ N₀ : ℕ, 1 ≤ origin₀ ∧ ∀ origin ≥ origin₀, ∀ N ≥ N₀, ∀ horizon,
      AdaptiveQueries.sampleLaw.real {sample | ∃ time,
        (1 / 100 : ℝ) ≤ (run origin horizon time sample).physical.registry.endpointLoad N} ≤
      Real.exp (-endpointTailConstant * (N : ℝ) ^ (11 / 20 : ℝ)) := by
  obtain ⟨first, N₀, hfirst, htail⟩ := eventually_actual_endpoint_upper_tail a ha haUpper
  obtain ⟨second, hsecond, hdata⟩ := eventually_endpoint_run_data a ha haUpper
  refine ⟨max first second, N₀, hfirst.trans (le_max_left _ _), ?_⟩
  intro origin horigin N hN horizon
  have hf : first ≤ origin := (le_max_left _ _).trans horigin
  have hs : second ≤ origin := (le_max_right _ _).trans horigin
  let event : ℕ → Set AdaptiveQueries.Sample := fun time =>
    {sample | (1 / 100 : ℝ) ≤ (run origin horizon time sample).physical.registry.endpointLoad N}
  have hmono : Monotone event := by
    intro earlier later htime sample hearlier
    change (1 / 100 : ℝ) ≤ (run origin horizon earlier sample).physical.registry.endpointLoad N at hearlier
    change (1 / 100 : ℝ) ≤ (run origin horizon later sample).physical.registry.endpointLoad N
    apply hearlier.trans
    rw [(hdata origin hs horizon earlier sample).2.2 N, (hdata origin hs horizon later sample).2.2 N]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono htime)
    intro j _ _
    exact Endpoints.endpointLoad_nonneg _ _ _ _
  have hbound : AdaptiveQueries.sampleLaw (⋃ time, event time) ≤
      ENNReal.ofReal (Real.exp (-endpointTailConstant * (N : ℝ) ^ (11 / 20 : ℝ))) := by
    rw [hmono.measure_iUnion]
    apply iSup_le
    intro time
    have h := ENNReal.ofReal_le_ofReal (htail origin hf N hN horizon time)
    rw [ofReal_measureReal] at h
    exact h
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hreal
  have hevent : {sample | ∃ time,
      (1 / 100 : ℝ) ≤ (run origin horizon time sample).physical.registry.endpointLoad N} =
      ⋃ time, event time := by ext sample; simp only [Set.mem_setOf_eq, Set.mem_iUnion, event]
  rw [hevent]
  exact hreal


end
end TailPacking.RuntimeEndpoints
