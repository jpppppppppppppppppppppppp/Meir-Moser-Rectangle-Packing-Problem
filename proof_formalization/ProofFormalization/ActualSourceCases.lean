import ProofFormalization.ActualSourceObservables
import ProofFormalization.SourceRegionFreeze
import ProofFormalization.SourceFreezeAE
import ProofFormalization.RuntimeMainData

/-! Actual source histories split by their first physical freeze and finite key set. -/
namespace TailPacking.ActualSourceCases

open Set MeasureTheory ProbabilityTheory PackingState Scheduling ConstructionRuntime
  ConstructionRuntimeMeasurability ProtocolMeasurability PhysicalMeasurability ActualSourcePool
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 200000
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Bins.binStart Bins.binLength sourceCapacity workingBins
local instance casePermutationMeasurableSpace (size : ℕ) : MeasurableSpace (Equiv.Perm (Fin size)) := ⊤

abbrev FreezeCase := ℕ × Finset PieceId
abbrev decision := RuntimeMain.runtimeDecision
abbrev historyState := RuntimeMain.historyState

def caseKeys (pool : Finset PieceId) (bins : Finset ℕ) : Fin pool.card ⊕ Fin bins.card → ℕ
  | .inl index => RuntimeKeys.quota (pool.equivFin.symm index).val
  | .inr index => RuntimeKeys.permutation (bins.orderEmbOfFin rfl index)

theorem caseKeys_injective (pool : Finset PieceId) (bins : Finset ℕ) : Function.Injective (caseKeys pool bins) := by
  intro left right heq
  cases left with
  | inl r =>
    cases right with
    | inl s => exact congrArg Sum.inl (pool.equivFin.symm.injective (Subtype.ext (RuntimeKeys.quota_injective heq)))
    | inr b => exact (RuntimeKeys.quota_ne_permutation _ _ heq).elim
  | inr b =>
    cases right with
    | inl r => exact (RuntimeKeys.quota_ne_permutation _ _ heq.symm).elim
    | inr c => exact congrArg Sum.inr ((bins.orderEmbOfFin rfl).injective (RuntimeKeys.permutation_injective heq))

theorem measurable_sourceKeys (m : ℕ) (bins : Finset ℕ) : Measurable (fun registry => sourceKeys registry m bins) := by
  apply measurable_dynamic_finset_filter
  · exact measurable_registry_registered
  · intro key
    have hh := measurable_job_height.comp ((measurable_pi_apply key).comp measurable_registry_records)
    have hc := (AllocationMeasurability.measurable_completeBins m).comp hh
    exact hc ((Set.to_countable {complete : Finset ℕ | ∃ bin ∈ bins, bin ∈ complete}).measurableSet)

def inputGood (registry : Registry) (N : ℕ) : Prop :=
  ∀ index ∈ comparisonPositions ((N : ℝ) ^ (4 / 5 : ℝ)),
    registry.principalLoad index ≤ (85 / 100 : ℝ) ∧ registry.endpointLoad index ≤ (1 / 100 : ℝ)

theorem measurableSet_inputGood (N : ℕ) : MeasurableSet {registry : Registry | inputGood registry N} := by
  simp only [inputGood, Set.setOf_forall]
  apply MeasurableSet.iInter
  intro index
  apply MeasurableSet.iInter
  intro _
  exact (measurableSet_le (measurable_principalLoad index) measurable_const).inter
    (measurableSet_le (measurable_endpointLoad index) measurable_const)

def freezeEvent (m horizon N : ℕ) (c : FreezeCase) : Set (AdaptiveQueries.History c.1) :=
  {history | SourceFreeze.FirstReached (PrincipalLedger.historyCursor m horizon)
      (PrincipalLedger.physicalFreezeIndex m N) c.1 history ∧
    sourceKeys (historyState m horizon c.1 history).physical.registry m
      (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))) = c.2}

theorem measurableSet_freezeEvent (m horizon N : ℕ) (c : FreezeCase) : MeasurableSet (freezeEvent m horizon N c) := by
  apply (SourceFreeze.measurableSet_firstReached (PrincipalLedger.historyCursor m horizon)
    (fun time => measurable_physical_cursor.comp (measurable_runtime_physical.comp
      (RuntimeMain.measurable_historyState m horizon time))) _ _).inter
  exact measurableSet_eq_fun
    ((measurable_sourceKeys m _).comp (measurable_physical_registry.comp
      (measurable_runtime_physical.comp (RuntimeMain.measurable_historyState m horizon c.1)))) measurable_const

theorem freezeEvent_disjoint (m horizon N : ℕ) : Pairwise (fun c d : FreezeCase => Disjoint
    ((AdaptiveQueries.history (QueryMachine.policy (decision m horizon)) c.1) ⁻¹' freezeEvent m horizon N c)
    ((AdaptiveQueries.history (QueryMachine.policy (decision m horizon)) d.1) ⁻¹' freezeEvent m horizon N d)) := by
  intro c d hne
  rcases c with ⟨time, pool⟩
  rcases d with ⟨otherTime, otherPool⟩
  by_cases ht : time = otherTime
  · subst otherTime
    apply Set.disjoint_left.mpr
    intro sample hc hd
    have hp : pool = otherPool := hc.2.symm.trans hd.2
    exact hne (by simp only [hp])
  · exact (SourceFreeze.firstReached_events_disjoint (QueryMachine.policy (decision m horizon))
      (PrincipalLedger.historyCursor m horizon) (PrincipalLedger.physicalFreezeIndex m N) ht).mono
      (fun _ h => h.1) (fun _ h => h.1)

def badSection (m horizon N : ℕ) (c : FreezeCase) :
    Set (AdaptiveQueries.History c.1 × SourceCoordinates c.2 m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))) :=
  {input | inputGood (historyState m horizon c.1 input.1).physical.registry N ∧
    input.2 ∈ literalBad (historyState m horizon c.1 input.1).physical.registry c.2 m
      (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))) N}

theorem measurable_registry_and_source (m horizon time : ℕ) (poolKeys : Finset PieceId) (bins : Finset ℕ) :
    Measurable (fun input : AdaptiveQueries.History time × SourceCoordinates poolKeys m bins =>
      ((historyState m horizon time input.1).physical.registry, input.2)) := by
  exact (measurable_physical_registry.comp (measurable_runtime_physical.comp
    ((RuntimeMain.measurable_historyState m horizon time).comp measurable_fst))).prodMk measurable_snd

theorem measurableSet_registry_section (m horizon N time : ℕ) (poolKeys : Finset PieceId) (bins : Finset ℕ) :
    MeasurableSet {input : AdaptiveQueries.History time × SourceCoordinates poolKeys m bins |
      inputGood (historyState m horizon time input.1).physical.registry N ∧
      input.2 ∈ literalBad (historyState m horizon time input.1).physical.registry poolKeys m bins N} := by
  have hmap := measurable_registry_and_source m horizon time poolKeys bins
  have hg := (measurableSet_inputGood N).preimage hmap.fst
  have hb := (measurableSet_literalBad poolKeys m bins N).preimage hmap
  exact hg.inter hb

theorem measurableSet_badSection (m horizon N : ℕ) (c : FreezeCase) : MeasurableSet (badSection m horizon N c) :=
  measurableSet_registry_section m horizon N c.1 c.2 (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))

def frozenBad (m horizon N : ℕ) : Set AdaptiveQueries.Sample :=
  ⋃ c : FreezeCase,
    ((AdaptiveQueries.history (QueryMachine.policy (decision m horizon)) c.1) ⁻¹' freezeEvent m horizon N c) ∩
    ((fun sample => (AdaptiveQueries.history (QueryMachine.policy (decision m horizon)) c.1 sample,
      PoolSampling.sourceRandomness (QueryMachine.businessKey ∘ caseKeys c.2 (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))))
        (sourceCapacity m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))) sample)) ⁻¹' badSection m horizon N c)

end
end TailPacking.ActualSourceCases
