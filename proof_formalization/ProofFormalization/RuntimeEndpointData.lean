import ProofFormalization.ConstructionRuntimeMeasurability
import ProofFormalization.RuntimeFreshness
import ProofFormalization.EndpointSampling

/-! Predictable actual endpoint-row data and the genuinely fresh split reply. -/
namespace TailPacking.RuntimeEndpoints

open Set MeasureTheory ProbabilityTheory PackingState Scheduling ConstructionRuntime
  ConstructionRuntimeMeasurability

noncomputable section
set_option maxHeartbeats 800000

abbrev runtimeDecision (origin horizon : ℕ) : QueryMachine.Decision :=
  QueryMachine.stateDecision (initial origin) command (step origin horizon)

def rowParameters (state : ConstructionRuntime.State) : ℝ × ℝ :=
  if state.phase = .split then
    match state.row with
    | none => (0, 1)
    | some row => (row.H, row.endpoint)
  else (0, 1)

theorem rowParameters_split {state : ConstructionRuntime.State} (hphase : state.phase = .split)
    {row : RowOperation.PrescribedRow} (hrow : state.row = some row) :
    rowParameters state = (row.H, row.endpoint) := by simp only [rowParameters, hphase, ↓reduceIte, hrow]

theorem rowParameters_other {state : ConstructionRuntime.State} (hphase : state.phase ≠ .split) :
    rowParameters state = (0, 1) := by simp only [rowParameters, if_neg hphase]

theorem rowParameters_nonneg (state : ConstructionRuntime.State) :
    0 ≤ (rowParameters state).1 ∧ 0 < (rowParameters state).2 := by
  unfold rowParameters
  split
  · split
    · norm_num
    · exact ⟨RowOperation.PrescribedRow.height_pos _ |>.le, RowOperation.PrescribedRow.endpoint_positive _⟩
  · norm_num

theorem measurable_rowParameters : Measurable rowParameters := by
  unfold rowParameters
  apply Measurable.ite (measurableSet_eq_fun measurable_runtime_phase measurable_const) _ measurable_const
  apply measurable_row_cases _ (fun _ => (0, 1)) (fun row _ => (row.H, row.endpoint))
    measurable_runtime_row measurable_const
  exact (CheckedRows.measurable_row_height.comp measurable_fst).prodMk
    (CheckedRows.measurable_row_endpoint.comp measurable_fst)

theorem fractionalLoad_zero_width (N : ℕ) (H : ℝ) : Jobs.fractionalLoad N 0 H = 0 := by
  unfold Jobs.fractionalLoad
  split_ifs with hmem
  · have hH : 0 ≤ H := (show 0 ≤ Windows.windowFunction 1 N by unfold Windows.windowFunction; positivity).trans hmem.2.1
    have hz : Jobs.jobDemand 0 H = 0 := by
      unfold Jobs.jobDemand Geometry.rowDemand
      apply Nat.floor_of_nonpos
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by unfold Jobs.endpointReserve; positivity))
        (by unfold Jobs.maximumWidth; positivity)
    simp only [hz, Nat.cast_zero, zero_div]
  · rfl

theorem endpointLoad_zero_height (N : ℕ) (e theta : ℝ) : Endpoints.endpointLoad N 0 e theta = 0 := by
  simp only [Endpoints.endpointLoad, fractionalLoad_zero_width, add_zero]

theorem split_reply_eq_nextMark {origin horizon time : ℕ} {sample : AdaptiveQueries.Sample}
    (hphase : (run origin horizon time sample).phase = .split) :
    QueryMachine.actualReply (runtimeDecision origin horizon) time sample =
      some (AdaptiveQueries.nextMark (runtimePolicy origin horizon) time sample) := by
  have hcommand : runtimeDecision origin horizon time
      (AdaptiveQueries.history (runtimePolicy origin horizon) time sample) =
        some (RuntimeKeys.endpointSplit (run origin horizon time sample).physical.cursor) := by
    change command (run origin horizon time sample) = _
    simp only [command, hphase]
  have hkey := QueryMachine.cache_miss_reads_business (runtimeDecision origin horizon) time sample _
    hcommand (endpointSplit_cache_miss hphase)
  rw [QueryMachine.actualReply_query _ _ _ _ hcommand]
  congr 1
  change sample _ = sample _
  exact congrArg sample hkey.symm

theorem splitMark_eq_cutMark {mark : ℝ} (hmark : mark ∈ Ico (0 : ℝ) 1) :
    splitMark mark = Endpoints.cutMark mark := by
  unfold splitMark Endpoints.cutMark
  rw [unitMark_eq_of_mem hmark]

theorem measurable_runtimePolicy (origin horizon time : ℕ) :
    Measurable (runtimePolicy origin horizon time) :=
  QueryMachine.measurable_policy (runtimeDecision origin horizon)
    (QueryMachine.measurable_stateDecision (initial origin) command (step origin horizon)
      measurable_command (measurable_step origin horizon)) time

def queryFiltration (origin horizon : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace AdaptiveQueries.Sample) :=
  AdaptiveQueries.historyFiltration (runtimePolicy origin horizon) (measurable_runtimePolicy origin horizon)

theorem run_predictable (origin horizon time : ℕ) :
    Measurable[queryFiltration origin horizon time] (run origin horizon time) :=
  QueryMachine.machineState_predictable (initial origin) command (step origin horizon)
    measurable_command (measurable_step origin horizon) time

def nextSplitMark (origin horizon time : ℕ) (sample : AdaptiveQueries.Sample) : ℝ :=
  Endpoints.cutMark (AdaptiveQueries.nextMark (runtimePolicy origin horizon) time sample)

theorem nextSplitMark_adapted (origin horizon time : ℕ) :
    Measurable[queryFiltration origin horizon (time + 1)] (nextSplitMark origin horizon time) :=
  Endpoints.measurable_cutMark.comp (AdaptiveQueries.nextMark_adapted (runtimePolicy origin horizon)
    (measurable_runtimePolicy origin horizon) time)

theorem nextSplitMark_law_indep (origin horizon time : ℕ) :
    AdaptiveQueries.sampleLaw.map (nextSplitMark origin horizon time) = Endpoints.splitLaw ∧
      Indep (queryFiltration origin horizon time) ((borel ℝ).comap (nextSplitMark origin horizon time))
        AdaptiveQueries.sampleLaw := by
  have hmeas := measurable_runtimePolicy origin horizon
  have hnext := AdaptiveQueries.measurable_nextMark (runtimePolicy origin horizon) hmeas time
  have hlaw := AdaptiveQueries.nextMark_uniformLaw (runtimePolicy origin horizon) hmeas time
    (runtimePolicy_fresh origin horizon time)
  have hindep := AdaptiveQueries.history_indep_nextMark (runtimePolicy origin horizon) hmeas time
    (runtimePolicy_fresh origin horizon time)
  have h := Endpoints.fresh_cutMark AdaptiveQueries.sampleLaw
    (AdaptiveQueries.history (runtimePolicy origin horizon) time)
    (AdaptiveQueries.nextMark (runtimePolicy origin horizon) time) hnext hlaw hindep
  exact ⟨h.1, (IndepFun_iff_Indep _ _ _).mp h.2⟩

theorem nextMark_ae_mem (origin horizon time : ℕ) :
    ∀ᵐ sample ∂AdaptiveQueries.sampleLaw,
      AdaptiveQueries.nextMark (runtimePolicy origin horizon) time sample ∈ Ico (0 : ℝ) 1 := by
  have hnext := AdaptiveQueries.measurable_nextMark (runtimePolicy origin horizon)
    (measurable_runtimePolicy origin horizon) time
  apply ae_of_ae_map hnext.aemeasurable
  rw [AdaptiveQueries.nextMark_uniformLaw (runtimePolicy origin horizon)
    (measurable_runtimePolicy origin horizon) time (runtimePolicy_fresh origin horizon time)]
  exact ae_restrict_mem measurableSet_Ico


end
end TailPacking.RuntimeEndpoints
