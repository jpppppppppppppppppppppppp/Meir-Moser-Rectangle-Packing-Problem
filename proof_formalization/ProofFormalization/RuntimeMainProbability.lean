import ProofFormalization.RuntimeMainBands
import ProofFormalization.RuntimeMainDisjoint

/-! Main-row compensation for the actual execution, with no future-success conditioning. -/
namespace TailPacking.RuntimeMain

open Set MeasureTheory ProbabilityTheory PackingState Scheduling ConstructionRuntime
  ConstructionRuntimeMeasurability
open scoped BigOperators

noncomputable section
set_option maxHeartbeats 800000
attribute [local instance] Classical.propDecidable

def usedPositions (origin horizon N time : ℕ) (positions : Finset ℕ)
    (sample : AdaptiveQueries.Sample) : Finset ℕ :=
  (Finset.range time).biUnion (fun index => stateBandMembers N positions (run origin horizon index sample))

def queryLoad (origin horizon N time : ℕ) (positions : Finset ℕ)
    (sample : AdaptiveQueries.Sample) : ℝ :=
  ∑ index ∈ Finset.range time, QueryMainGroups.requestedGroupLoad (runtimeDecision origin horizon)
    (bandMembers origin horizon N positions) (bandReference origin horizon N)
    (heightKey origin horizon) N index sample

def usedWeight (origin horizon N time : ℕ) (positions : Finset ℕ)
    (sample : AdaptiveQueries.Sample) : ℝ :=
  ∑ index ∈ usedPositions origin horizon N time positions sample,
    FixedPoolPrincipal.positionWeight N (1 / 1000) index

theorem group_subset_used {origin horizon N time index : ℕ} (hindex : index < time)
    (positions : Finset ℕ) (sample : AdaptiveQueries.Sample) :
    stateBandMembers N positions (run origin horizon index sample) ⊆
      usedPositions origin horizon N time positions sample := by
  intro value hvalue
  exact Finset.mem_biUnion.mpr ⟨index, Finset.mem_range.mpr hindex, hvalue⟩

theorem usedPositions_subset (origin horizon N time : ℕ) (positions : Finset ℕ)
    (sample : AdaptiveQueries.Sample) : usedPositions origin horizon N time positions sample ⊆ positions := by
  intro value hvalue
  obtain ⟨index, _, hmember⟩ := Finset.mem_biUnion.mp hvalue
  exact (stateBandMembers_subset N positions _).2 hmember

/-- The comparison set is the union of groups actually queried. It is always
valid, even on paths where another source bin will later fail. -/
theorem eventually_actual_main_compensation (a K : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5)
    (hK : 0 ≤ K) :
    ∃ m₀ N₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀, ∀ N ≥ N₀,
      ∀ horizon time : ℕ, ∀ positions : Finset ℕ,
      (∀ index ∈ positions,
        (N : ℝ) ^ (4 / 5 : ℝ) - K * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) ≤ (index : ℝ) ∧
        (index : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
          K * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ)) →
      ∀ u : ℝ, 0 < u →
      AdaptiveQueries.sampleLaw.real {sample |
        usedWeight m horizon N time positions sample + u ≤ queryLoad m horizon N time positions sample} ≤
      Real.exp (-(u ^ 2 / (256 * ((81 / 100 : ℝ) + u / 3))) * (N : ℝ) ^ (1 / 5 : ℝ)) := by
  obtain ⟨b, hb, hdisjoint⟩ := eventually_members_pairwiseDisjoint a ha haUpper
  obtain ⟨c, _, horder⟩ := eventually_run_height_group_order a ha haUpper
  obtain ⟨d, Z₀, htail⟩ := QueryMainGroups.eventually_actual_query_main_tail K hK
  have hlim : Filter.Tendsto (fun N : ℕ => (1 / 2 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num)
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨e, he⟩ := Filter.eventually_atTop.mp (hlim.eventually (Filter.eventually_ge_atTop Z₀))
  refine ⟨max b c, max d e, hb.trans (le_max_left _ _), ?_⟩
  intro m hm N hN horizon time positions henvelope u hu
  have hbm := (le_max_left b c).trans hm
  have hcm := (le_max_right b c).trans hm
  have hm1 : 1 ≤ m := hb.trans hbm
  apply htail N ((le_max_left d e).trans hN) (runtimeDecision m horizon)
    (QueryMachine.measurable_stateDecision (initial m) command (step m horizon)
      measurable_command (measurable_step m horizon))
    (bandMembers m horizon N positions) (bandReference m horizon N) (heightKey m horizon)
    time (usedPositions m horizon N time positions)
    (measurable_bandMembers m horizon N positions) (measurable_bandReference m horizon N)
    (firstHeightRequests_band m horizon N time positions) _ _ _ _ u hu
  · intro index _ sample
    change Z₀ ≤ stateBandReference N (run m horizon index sample) ∧ _
    have hbounds := stateBandReference_bounds N (run m horizon index sample)
    refine ⟨(he N ((le_max_right d e).trans hN)).trans hbounds.1, hbounds.1, hbounds.2, ?_⟩
    intro value hvalue
    change value ∈ stateBandMembers N positions (run m horizon index sample) at hvalue
    have hdata := stateBandMembers_mem hvalue
    have hge := (horder m hcm horizon index sample hdata.2.1).1 value hdata.2.2.1
    have hmvalue := (run_cursor_bounds m horizon index sample).1.trans hge
    refine ⟨hm1.trans hmvalue, ?_⟩
    change stateBandReference N (run m horizon index sample) ≤ (value : ℝ)
    rw [stateBandReference, if_pos hdata.1]
    exact_mod_cast hge
  · intro sample index hindex
    exact group_subset_used hindex positions sample
  · intro sample first hfirst later hlater hne
    apply (hdisjoint m hbm horizon time sample hfirst hlater hne).mono
    · exact (stateBandMembers_subset N positions _).1
    · exact (stateBandMembers_subset N positions _).1
  · intro sample value hvalue
    exact henvelope value (usedPositions_subset m horizon N time positions sample hvalue)

/-- On any particular good-source path, a larger terminal set can replace the
actually used comparison positions by a deterministic inequality. -/
theorem usedWeight_le_terminal (origin horizon N time : ℕ) (positions terminal : Finset ℕ)
    (sample : AdaptiveQueries.Sample)
    (hsub : usedPositions origin horizon N time positions sample ⊆ terminal) :
    usedWeight origin horizon N time positions sample ≤
      ∑ index ∈ terminal, FixedPoolPrincipal.positionWeight N (1 / 1000) index := by
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro index _ _
  exact FixedPoolPrincipal.positionWeight_nonneg N index _ (by norm_num)

end
end TailPacking.RuntimeMain
