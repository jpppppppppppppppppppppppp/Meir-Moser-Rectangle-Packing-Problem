import ProofFormalization.RuntimePrincipalComparison
import ProofFormalization.ActualSourceEventBridge
import ProofFormalization.PersistentDetection
import ProofFormalization.StretchedTail

/-! The actual least principal obstruction has a summable tail. The frozen
source bound and persistent main detection refer to the same real execution. -/
namespace TailPacking.RuntimePrincipal

open Set MeasureTheory PackingState Scheduling ConstructionRuntime PrincipalLedger
  ActualSourcePool RuntimeMain RuntimeObstructions
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000

/-- Remove only the actual frozen-source bad event. A remaining principal
obstruction is persistently detected by fixed-time main compensation. -/
theorem eventually_reduced_without_source_tail (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ N₀ : ℕ, 1 ≤ m₀ ∧ 1 ≤ N₀ ∧ ∀ m ≥ m₀, ∀ horizon N : ℕ, N₀ ≤ N →
      AdaptiveQueries.sampleLaw (reducedPrincipal m horizon N \ ActualSourceCases.frozenBad m horizon N) ≤
        ENNReal.ofReal (Real.exp (-mainRate * (N : ℝ) ^ (1 / 5 : ℝ))) := by
  obtain ⟨b, n₁, hb, _, hpersist⟩ := eventually_reduced_main_persistence a ha haUpper
  obtain ⟨c, _, hfreeze⟩ := eventually_positive_load_has_freeze a ha haUpper
  obtain ⟨d, n₂, _, _, hinput⟩ := eventually_reducedPrincipal_comparison_inputs
  obtain ⟨e, n₃, _, _, htail⟩ := eventually_main_compensation_tail a ha haUpper
  have hlim := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp tendsto_natCast_atTop_atTop
  obtain ⟨large, hlarge⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (Filter.eventually_ge_atTop ((1000 : ℝ) ^ 4)))
  refine ⟨max b (max c (max d e)), max 1 (max n₁ (max n₂ (max n₃ large))),
    hb.trans (le_max_left _ _), le_max_left _ _, ?_⟩
  intro m hm horizon N hN
  have hbm : b ≤ m := (le_max_left _ _).trans hm
  have hcm : c ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hdm : d ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
  have hem : e ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
  have hn₁ : n₁ ≤ N := by omega
  have hn₂ : n₂ ≤ N := by omega
  have hn₃ : n₃ ≤ N := by omega
  have hL : large ≤ N := by omega
  have hS := hlarge N hL
  have hS40 : (40 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ) :=
    (by norm_num : (40 : ℝ) ^ 4 ≤ 1000 ^ 4).trans hS
  let events : ℕ → Set AdaptiveQueries.Sample :=
    fun time => {sample | (1 / 50 : ℝ) ≤ mainCompensation m horizon N time sample}
  have hdetected : ∀ᵐ sample ∂AdaptiveQueries.sampleLaw,
      sample ∈ reducedPrincipal m horizon N \ ActualSourceCases.frozenBad m horizon N →
      ∃ start, ∀ time, start ≤ time → sample ∈ events time := by
    filter_upwards [hpersist m hbm horizon N hn₁ hS] with sample hs
    intro hsample
    obtain ⟨badTime, hbad⟩ := hsample.1.1.2.1
    have hpositive : 0 < (run m horizon badTime sample).physical.registry.principalLoad N :=
      (by norm_num : (0 : ℝ) < 85 / 100).trans hbad
    obtain ⟨first, _, hfirst, hcursor⟩ := hfreeze m hcm horizon badTime sample N hS40 hpositive
    have hgood : ActualSourceCases.inputGood (run m horizon first sample).physical.registry N := by
      intro index hindex
      exact hinput m hdm horizon N sample hn₂ hsample.1 index hindex first
    have hnot : sample ∉ RuntimePrincipal.frozenBad m horizon first N := by
      intro hbadSource
      exact hsample.2 (ActualSourceCases.actual_bad_mem_frozenBad m horizon N first sample
        hfirst hgood hbadSource)
    exact hs hsample.1 first hcursor hnot
  apply (measure_mono_ae hdetected).trans
  apply PersistentDetection.measure_eventually_always_le AdaptiveQueries.sampleLaw events
  intro time
  have ht := ENNReal.ofReal_le_ofReal (htail m hem N hn₃ horizon time)
  rw [ofReal_measureReal] at ht
  exact ht

def principalRate : ℝ := min (PartialPool.fullPoolRate 16) mainRate

theorem principalRate_pos : 0 < principalRate :=
  lt_min (PartialPool.fullPoolRate_pos (by norm_num)) mainRate_pos

/-- All four losses are now counted for the actual execution: capacity,
quota fluctuations, bin permutations, and main-query compensation. -/
theorem eventually_reduced_principal_tail (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀, ∀ horizon N : ℕ, m ≤ N →
      AdaptiveQueries.sampleLaw (reducedPrincipal m horizon N) ≤
        StretchedTail.budget 4 principalRate (7 / 50) N := by
  obtain ⟨b, n₁, hb, hsource⟩ := ActualSourceCases.eventually_frozen_source_bad_probability a ha haUpper
  obtain ⟨c, n₂, _, hn₂, hmain⟩ := eventually_reduced_without_source_tail a ha haUpper
  refine ⟨max b (max c (max n₁ n₂)), hb.trans (le_max_left _ _), ?_⟩
  intro m hm horizon N hmN
  have hbm : b ≤ m := (le_max_left _ _).trans hm
  have hcm : c ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hn₁ : n₁ ≤ N := by omega
  have hn₂N : n₂ ≤ N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hn₂.trans hn₂N
  have hsourceTail := hsource m hbm horizon N hn₁
  have hmainTail := hmain m hcm horizon N hn₂N
  let error := Real.exp (-principalRate * (N : ℝ) ^ (7 / 50 : ℝ))
  have hsourceExp : Real.exp (-PartialPool.fullPoolRate 16 * (N : ℝ) ^ (7 / 50 : ℝ)) ≤ error := by
    apply Real.exp_le_exp.mpr
    simpa only [neg_mul, principalRate] using
      neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left (PartialPool.fullPoolRate 16) mainRate)
        (Real.rpow_nonneg (Nat.cast_nonneg N) (7 / 50 : ℝ)))
  have hmainExp : Real.exp (-mainRate * (N : ℝ) ^ (1 / 5 : ℝ)) ≤ error := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul (min_le_right (PartialPool.fullPoolRate 16) mainRate)
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (7 / 50 : ℝ) ≤ 1 / 5))
      (Real.rpow_nonneg (Nat.cast_nonneg N) (7 / 50 : ℝ)) mainRate_pos.le
    simpa only [neg_mul, principalRate] using neg_le_neg h
  have hcover : reducedPrincipal m horizon N ⊆
      ActualSourceCases.frozenBad m horizon N ∪
        (reducedPrincipal m horizon N \ ActualSourceCases.frozenBad m horizon N) := by
    intro sample hs
    by_cases hb : sample ∈ ActualSourceCases.frozenBad m horizon N
    · exact Or.inl hb
    · exact Or.inr ⟨hs, hb⟩
  calc
    _ ≤ AdaptiveQueries.sampleLaw (ActualSourceCases.frozenBad m horizon N) +
        AdaptiveQueries.sampleLaw (reducedPrincipal m horizon N \ ActualSourceCases.frozenBad m horizon N) :=
      (measure_mono hcover).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (3 * Real.exp (-PartialPool.fullPoolRate 16 * (N : ℝ) ^ (7 / 50 : ℝ))) +
        ENNReal.ofReal (Real.exp (-mainRate * (N : ℝ) ^ (1 / 5 : ℝ))) := add_le_add hsourceTail hmainTail
    _ ≤ ENNReal.ofReal (3 * error) + ENNReal.ofReal error :=
      add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsourceExp (by norm_num)))
        (ENNReal.ofReal_le_ofReal hmainExp)
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 3 * error) (Real.exp_nonneg _)]
      congr 1
      change 3 * error + error = 4 * error
      ring

end
end TailPacking.RuntimePrincipal
