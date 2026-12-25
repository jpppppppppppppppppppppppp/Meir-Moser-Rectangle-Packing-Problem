import ProofFormalization.RuntimeUnionBound
import ProofFormalization.Target

/-! CONDITIONAL closing theorem. The remaining principal-tail input is
explicit in the elaborated theorem type, never introduced as an axiom. -/
namespace TailPacking.RuntimeObstructions

open Set MeasureTheory ProbabilityTheory Filter PackingState Scheduling ConstructionRuntime
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 800000

/-- A bad event of probability strictly below one leaves an actual sample
outside it; no measurability or independent-family premise is hidden here. -/
theorem exists_sample_outside {event : Set AdaptiveQueries.Sample}
    (h : AdaptiveQueries.sampleLaw event < 1) : ∃ sample, sample ∉ event := by
  classical
  by_contra hnone
  have hall : ∀ sample, sample ∈ event := by simpa only [not_exists, not_not] using hnone
  have hevent : event = univ := Set.eq_univ_of_forall hall
  rw [hevent, measure_univ] at h
  exact (lt_irrefl (1 : ℝ≥0∞)) h

/-- Conditional closing interface for the proof of the manuscript. Only the
actual least-principal tail remains an explicit hypothesis. Endpoint, bin,
termination, finite geometry, compactness and zero uncovered area are proved
by the actual runtime modules used here. This is not an unconditional proof
of `OriginalTailPackingStatement` until `hprincipal` is supplied. -/
theorem original_target_of_reduced_principal_tail (constant rate : ℝ)
    (hconstant : 0 ≤ constant) (hrate : 0 < rate) (principalThreshold : ℕ)
    (hprincipal : ∀ origin, principalThreshold ≤ origin → ∀ horizon index, origin ≤ index →
      AdaptiveQueries.sampleLaw (reducedPrincipal origin horizon index) ≤
        StretchedTail.budget constant rate (7 / 50) index) : OriginalTailPackingStatement := by
  obtain ⟨b, hb, hother⟩ := eventually_endpoint_bin_budgets
  obtain ⟨g, hg, hpacking⟩ := eventually_finitePacking_of_no_origin (1 / 10) (by norm_num) (by norm_num)
  have he := StretchedTail.tendsto_budget_tail (constant := 1) (by norm_num)
    RuntimeEndpoints.endpointTailConstant_pos (show (0 : ℝ) < 11 / 20 by norm_num)
  have hbTail := StretchedTail.tendsto_budget_tail (constant := 1) (by norm_num)
    actualBinRate_pos (show (0 : ℝ) < 11 / 20 by norm_num)
  have hp := StretchedTail.tendsto_budget_tail hconstant hrate (show (0 : ℝ) < 7 / 50 by norm_num)
  have ht := (he.add hbTail).add hp
  simp only [add_zero] at ht
  obtain ⟨q, hq⟩ := Filter.eventually_atTop.mp (ht.eventually_lt_const (show (0 : ℝ≥0∞) < 1 by norm_num))
  apply original_target_iff_finite_prefixes.mpr
  refine ⟨max (max b g) (max principalThreshold q), ?_, ?_⟩
  · exact hb.trans ((le_max_left _ _).trans (le_max_left _ _))
  intro origin ho horizon _
  have hob : b ≤ origin := (le_max_left _ _).trans ((le_max_left _ _).trans ho)
  have hog : g ≤ origin := (le_max_right _ _).trans ((le_max_left _ _).trans ho)
  have hop : principalThreshold ≤ origin := (le_max_left _ _).trans ((le_max_right _ _).trans ho)
  have hoq : q ≤ origin := (le_max_right _ _).trans ((le_max_right _ _).trans ho)
  have hotherOrigin := hother origin hob horizon
  have hbound := obstruction_probability_le_tails origin horizon
    (StretchedTail.budget constant rate (7 / 50))
    (StretchedTail.budget 1 RuntimeEndpoints.endpointTailConstant (11 / 20))
    (StretchedTail.budget 1 actualBinRate (11 / 20))
    (hprincipal origin hop horizon) hotherOrigin.1 hotherOrigin.2
  have hsmall : AdaptiveQueries.sampleLaw (anyObstruction origin horizon) < 1 :=
    hbound.trans_lt (hq origin hoq)
  obtain ⟨sample, hsafe⟩ := exists_sample_outside hsmall
  exact hpacking origin hog horizon sample
    (no_origin_of_not_anyObstruction (hb.trans hob) horizon sample hsafe)

end
end TailPacking.RuntimeObstructions
