import ProofFormalization.RuntimeMainRelativeSupport
import ProofFormalization.RuntimeSourceCost

/-! The actual principal ledger splits into a fixed-source allocation cost and
the compensated actual main-query excess. No successful future run is assumed. -/
namespace TailPacking.PrincipalLedger

open Set MeasureTheory PackingState Scheduling ConstructionRuntime RuntimeMain RuntimeInherited ActualSourcePool
noncomputable section

theorem principalLoad_le_source_and_main_excess {m : ℕ} {runtime : Physical.State}
    {entries : List Entry} (trace : Trace m runtime entries) (N : ℕ)
    (source query weight : ℝ) (hmain : mainEntriesLoad entries N ≤ query)
    (hsource : inheritedEntriesLoad entries N + weight ≤ source) :
    runtime.registry.principalLoad N ≤ source + (query - weight) := by
  rw [trace.principalLoad_split N]
  linarith

theorem source_or_main_excess {principal source query weight p q : ℝ}
    (hbound : principal ≤ source + (query - weight)) (hpositive : p + q < principal) :
    p ≤ source ∨ weight + q ≤ query := by
  by_cases hsource : p ≤ source
  · exact Or.inl hsource
  · exact Or.inr (by linarith)

/-- The working-bin coverage is relative to the actual initial cutoff. The
source term uses cached positions only and immutable records at a real freeze. -/
theorem eventually_actual_principal_cost (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∀ horizon time N : ℕ, (1000 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ) →
      ∀ᵐ sample ∂AdaptiveQueries.sampleLaw, ∀ first last : ℕ, time ≤ last → first ≤ last →
        (run m horizon first sample).physical.cursor = physicalFreezeIndex m N →
        (run m horizon time sample).physical.registry.principalLoad N ≤
          cachedSourceCost (run m horizon first sample).physical.registry m N
            (regionPositions m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))) (run m horizon last sample) +
          (queryLoad m horizon N time (regionPositions m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))) sample -
            usedWeight m horizon N time (regionPositions m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))) sample) := by
  obtain ⟨b, hb, hmain⟩ := eventually_actual_working_main_ledger_bound a ha haUpper
  obtain ⟨c, _, hsource⟩ := eventually_actual_cached_source_cost a ha haUpper
  refine ⟨max b c, hb.trans (le_max_left _ _), ?_⟩
  intro m hm horizon time N hS
  have hbm := (le_max_left b c).trans hm
  have hcm := (le_max_right b c).trans hm
  have hS40 : (40 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ) :=
    (by norm_num : (40 : ℝ) ^ 4 ≤ 1000 ^ 4).trans hS
  filter_upwards [hmain m hbm horizon time N hS40] with sample hs
  obtain ⟨entries, trace, hoccurred, hmainbound⟩ := hs
  intro first last htime hfirst hfreeze
  have hsourcebound := hsource m hcm horizon time first last sample N htime hfirst hS hfreeze
    entries trace hoccurred
  exact principalLoad_le_source_and_main_excess trace N _ _ _ hmainbound hsourcebound

/-- Exact thresholds matching the source allocation event (83/100) and the
actual principal failure threshold (85/100). -/
theorem eventually_actual_principal_cost_dichotomy (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∀ horizon time N : ℕ, (1000 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ) →
      ∀ᵐ sample ∂AdaptiveQueries.sampleLaw, ∀ first last : ℕ, time ≤ last → first ≤ last →
        (run m horizon first sample).physical.cursor = physicalFreezeIndex m N →
        (85 / 100 : ℝ) < (run m horizon time sample).physical.registry.principalLoad N →
        (83 / 100 : ℝ) ≤ cachedSourceCost (run m horizon first sample).physical.registry m N
            (regionPositions m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))) (run m horizon last sample) ∨
          usedWeight m horizon N time (regionPositions m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))) sample +
              (2 / 100 : ℝ) ≤
            queryLoad m horizon N time (regionPositions m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))) sample := by
  obtain ⟨m₀, hm₀, hcost⟩ := eventually_actual_principal_cost a ha haUpper
  refine ⟨m₀, hm₀, ?_⟩
  intro m hm horizon time N hS
  filter_upwards [hcost m hm horizon time N hS] with sample hs
  intro first last htime hfirst hfreeze hfailure
  exact source_or_main_excess (hs first last htime hfirst hfreeze)
    (show (83 / 100 : ℝ) + 2 / 100 < _ by linarith)

/-- One null exceptional set suffices for all queried times and all target
indices. The source freezing time is obtained from the real positive load. -/
theorem eventually_actual_principal_failure_cost_origin (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ horizon : ℕ,
      ∀ᵐ sample ∂AdaptiveQueries.sampleLaw, ∀ time N : ℕ,
        (1000 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ) →
        (85 / 100 : ℝ) < (run m horizon time sample).physical.registry.principalLoad N →
        ∃ first ≤ time,
          SourceFreeze.FirstReached (historyCursor m horizon) (physicalFreezeIndex m N) first
            (AdaptiveQueries.history (runtimePolicy m horizon) first sample) ∧
          ((83 / 100 : ℝ) ≤ cachedSourceCost (run m horizon first sample).physical.registry m N
              (regionPositions m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))) (run m horizon time sample) ∨
            usedWeight m horizon N time (regionPositions m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))) sample +
                (2 / 100 : ℝ) ≤
              queryLoad m horizon N time (regionPositions m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))) sample) := by
  obtain ⟨b, hb, hcost⟩ := eventually_actual_principal_cost_dichotomy a ha haUpper
  obtain ⟨c, _, hfreeze⟩ := eventually_positive_load_has_freeze a ha haUpper
  refine ⟨max b c, hb.trans (le_max_left _ _), ?_⟩
  intro m hm horizon
  have hbm := (le_max_left b c).trans hm
  have hcm := (le_max_right b c).trans hm
  have hfor (time N : ℕ) : ∀ᵐ sample ∂AdaptiveQueries.sampleLaw,
      (1000 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ) →
      ∀ first last : ℕ, time ≤ last → first ≤ last →
        (run m horizon first sample).physical.cursor = physicalFreezeIndex m N →
        (85 / 100 : ℝ) < (run m horizon time sample).physical.registry.principalLoad N →
        (83 / 100 : ℝ) ≤ cachedSourceCost (run m horizon first sample).physical.registry m N
            (regionPositions m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))) (run m horizon last sample) ∨
          usedWeight m horizon N time (regionPositions m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))) sample +
              (2 / 100 : ℝ) ≤
            queryLoad m horizon N time (regionPositions m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))) sample := by
    by_cases hS : (1000 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ)
    · exact (hcost m hbm horizon time N hS).mono (fun _ h _ => h)
    · exact Filter.Eventually.of_forall (fun _ h => (hS h).elim)
  have hall := ae_all_iff.mpr (fun time => ae_all_iff.mpr (hfor time))
  filter_upwards [hall] with sample hs
  intro time N hS hfailure
  have hS40 : (40 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ) :=
    (by norm_num : (40 : ℝ) ^ 4 ≤ 1000 ^ 4).trans hS
  obtain ⟨first, hfirst, hhit, hcursor⟩ := hfreeze m hcm horizon time sample N hS40 (by linarith)
  exact ⟨first, hfirst, hhit, hs time N hS first time le_rfl hfirst hcursor hfailure⟩

end
end TailPacking.PrincipalLedger
