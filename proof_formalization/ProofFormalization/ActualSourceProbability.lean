import ProofFormalization.ActualSourceCases

/-! The actual first source freeze has the literal finite-pool tail, without a query-count factor. -/
namespace TailPacking.ActualSourceCases

open Set MeasureTheory ProbabilityTheory PackingState Scheduling ConstructionRuntime
  ConstructionRuntimeMeasurability ActualSourcePool
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000
local instance probabilityPermutationMeasurableSpace (size : ℕ) : MeasurableSpace (Equiv.Perm (Fin size)) := ⊤

theorem eventually_frozen_source_bad_probability (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ N₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀, ∀ horizon N : ℕ, N₀ ≤ N →
      AdaptiveQueries.sampleLaw (frozenBad m horizon N) ≤
        ENNReal.ofReal (3 * Real.exp (-PartialPool.fullPoolRate 16 * (N : ℝ) ^ (7 / 50 : ℝ))) := by
  obtain ⟨d, S₀, htail⟩ := eventually_literal_source_tail 16 6 (by norm_num) (by norm_num)
  obtain ⟨b, hb, hvalid⟩ := eventually_actual_working_pool_valid a ha haUpper S₀
  obtain ⟨c, _, hfreeze⟩ := eventually_source_freeze_properties a ha haUpper
  have hlim : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (4 / 5 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp tendsto_natCast_atTop_atTop
  obtain ⟨e, he⟩ := Filter.eventually_atTop.mp (hlim.eventually (Filter.eventually_ge_atTop ((1000 : ℝ) ^ 4)))
  refine ⟨max b c, max d e, hb.trans (le_max_left _ _), ?_⟩
  intro m hm horizon N hN
  have hbm := (le_max_left b c).trans hm
  have hcm := (le_max_right b c).trans hm
  have hm1 := hb.trans hbm
  have hS := he N ((le_max_right d e).trans hN)
  have hS100 : (100 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ) :=
    (by norm_num : (100 : ℝ) ^ 4 ≤ 1000 ^ 4).trans hS
  unfold frozenBad
  apply SourceFreeze.frozen_source_probability_countable_actual_cases
    (fun c : FreezeCase => c.2.card)
    (fun _ => (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))).card) Prod.fst
    (fun c => caseKeys c.2 (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))))
    (fun c => caseKeys_injective c.2 _) (fun _ => sourceCapacity m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))))
    (decision m horizon)
    (QueryMachine.measurable_stateDecision (initial m) command (step m horizon)
      measurable_command (measurable_step m horizon))
    (freezeEvent m horizon N) (measurableSet_freezeEvent m horizon N) _
    (freezeEvent_disjoint m horizon N)
    (badSection m horizon N) (measurableSet_badSection m horizon N) _
  · intro c sample hs
    rcases c with ⟨time, poolKeys⟩
    have hkeys : sourceKeys (run m horizon time sample).physical.registry m
        (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))) = poolKeys := hs.2
    subst poolKeys
    by_cases hi : inputGood (run m horizon time sample).physical.registry N
    · have hactual := hvalid m hbm horizon time sample N hS100 hm1 hi
      have ht := htail N ((le_max_left d e).trans hN) (run m horizon time sample).physical.registry
        m hm1 _ _ hactual
      have hevent : (Prod.mk (AdaptiveQueries.history (QueryMachine.policy (decision m horizon)) time sample) ⁻¹'
          badSection m horizon N (time, sourceKeys (run m horizon time sample).physical.registry m
            (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))))) =
          literalBad (run m horizon time sample).physical.registry
            (sourceKeys (run m horizon time sample).physical.registry m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))))
            m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))) N := by
        ext source
        change (inputGood (run m horizon time sample).physical.registry N ∧ _) ↔ _
        exact and_iff_right hi
      rw [hevent]
      have ht' := ENNReal.ofReal_le_ofReal ht
      rw [ofReal_measureReal] at ht'
      exact ht'
    · have hevent : (Prod.mk (AdaptiveQueries.history (QueryMachine.policy (decision m horizon)) time sample) ⁻¹'
          badSection m horizon N (time, sourceKeys (run m horizon time sample).physical.registry m
            (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))))) = ∅ := by
        ext source
        change (inputGood (run m horizon time sample).physical.registry N ∧ _) ↔ False
        simp only [hi, false_and]
      rw [hevent, measure_empty]
      exact zero_le _
  · intro c sample hs previous source
    rcases c with ⟨time, poolKeys⟩
    have hkeys : sourceKeys (run m horizon time sample).physical.registry m
        (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))) = poolKeys := hs.2
    subst poolKeys
    have hnot := (hfreeze m hcm horizon time sample N hS hs.1).1 previous.val previous.isLt source
    cases source <;> exact hnot

end
end TailPacking.ActualSourceCases
