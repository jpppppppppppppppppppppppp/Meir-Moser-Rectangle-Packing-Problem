import ProofFormalization.ActualSourceProbability
import ProofFormalization.ActualSourceSampling

/-! Literal bad outputs at an actual first freeze belong to the disjoint-case event. -/
namespace TailPacking.ActualSourceCases

open Set MeasureTheory PackingState Scheduling ConstructionRuntime ActualSourcePool
noncomputable section
set_option maxHeartbeats 300000
local instance bridgePermutationMeasurableSpace (size : ℕ) : MeasurableSpace (Equiv.Perm (Fin size)) := ⊤

theorem caseKeys_sourceKeys (registry : Registry) (m : ℕ) (bins : Finset ℕ) :
    caseKeys (sourceKeys registry m bins) bins = keys registry m bins := by
  funext source
  cases source <;> rfl

theorem measurableSet_frozenBad (m horizon N : ℕ) : MeasurableSet (frozenBad m horizon N) := by
  apply MeasurableSet.iUnion
  intro c
  have hh := AdaptiveQueries.measurable_history (QueryMachine.policy (decision m horizon))
    (QueryMachine.measurable_policy _
      (QueryMachine.measurable_stateDecision (initial m) command (step m horizon)
        ConstructionRuntimeMeasurability.measurable_command
        (ConstructionRuntimeMeasurability.measurable_step m horizon))) c.1
  exact ((measurableSet_freezeEvent m horizon N c).preimage hh).inter
    ((measurableSet_badSection m horizon N c).preimage
      (hh.prodMk (PoolSampling.measurable_sourceRandomness _ _)))

theorem actual_bad_mem_frozenBad (m horizon N first : ℕ) (sample : AdaptiveQueries.Sample)
    (hfirst : SourceFreeze.FirstReached (PrincipalLedger.historyCursor m horizon)
      (PrincipalLedger.physicalFreezeIndex m N) first
      (AdaptiveQueries.history (QueryMachine.policy (decision m horizon)) first sample))
    (hgood : inputGood (run m horizon first sample).physical.registry N)
    (hbad : actualSource (run m horizon first sample).physical.registry m
        (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))) sample ∈
      literalBad (run m horizon first sample).physical.registry
        (sourceKeys (run m horizon first sample).physical.registry m
          (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))))
        m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))) N) :
    sample ∈ frozenBad m horizon N := by
  apply Set.mem_iUnion.mpr
  refine ⟨(first, sourceKeys (run m horizon first sample).physical.registry m
    (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))), ⟨hfirst, rfl⟩, ?_⟩
  change inputGood (run m horizon first sample).physical.registry N ∧ _
  refine ⟨hgood, ?_⟩
  change PoolSampling.sourceRandomness (QueryMachine.businessKey ∘ caseKeys
    (sourceKeys (run m horizon first sample).physical.registry m
      (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))))
    (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))) _ sample ∈ _
  rw [caseKeys_sourceKeys]
  exact hbad

end
end TailPacking.ActualSourceCases
