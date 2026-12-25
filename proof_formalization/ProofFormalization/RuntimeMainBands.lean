import ProofFormalization.RuntimeMainData

/-! Predictable restriction of actual main queries to a fixed source band. -/
namespace TailPacking.RuntimeMain

open Set MeasureTheory ProbabilityTheory PackingState Scheduling ConstructionRuntime
  ConstructionRuntimeMeasurability PhysicalMeasurability

noncomputable section
set_option maxHeartbeats 800000
attribute [local instance] Classical.propDecidable

def inReferenceBand (N cursor : ℕ) : Prop :=
  (1 / 2 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) ≤ cursor ∧
    (cursor : ℝ) ≤ 2 * (N : ℝ) ^ (4 / 5 : ℝ)

def stateBandMembers (N : ℕ) (positions : Finset ℕ) (state : ConstructionRuntime.State) : Finset ℕ :=
  if inReferenceBand N state.physical.cursor then stateMembers state ∩ positions else ∅

def stateBandReference (N : ℕ) (state : ConstructionRuntime.State) : ℝ :=
  if inReferenceBand N state.physical.cursor then state.physical.cursor else (N : ℝ) ^ (4 / 5 : ℝ)

def bandMembers (origin horizon N : ℕ) (positions : Finset ℕ) : QueryMainGroups.Selection :=
  fun time transcript => stateBandMembers N positions (historyState origin horizon time transcript)

def bandReference (origin horizon N : ℕ) : QueryMainGroups.Reference :=
  fun time transcript => stateBandReference N (historyState origin horizon time transcript)

theorem measurable_stateBandMembers (N : ℕ) (positions : Finset ℕ) :
    Measurable (stateBandMembers N positions) := by
  have h : Measurable (fun input : ℕ × Finset ℕ =>
      if inReferenceBand N input.1 then input.2 ∩ positions else ∅) := Measurable.of_discrete
  exact h.comp ((measurable_physical_cursor.comp measurable_runtime_physical).prodMk measurable_stateMembers)

theorem measurable_stateBandReference (N : ℕ) : Measurable (stateBandReference N) := by
  have h : Measurable (fun cursor : ℕ =>
      if inReferenceBand N cursor then (cursor : ℝ) else (N : ℝ) ^ (4 / 5 : ℝ)) := Measurable.of_discrete
  exact h.comp (measurable_physical_cursor.comp measurable_runtime_physical)

theorem measurable_bandMembers (origin horizon N : ℕ) (positions : Finset ℕ) (time : ℕ) :
    Measurable (bandMembers origin horizon N positions time) :=
  (measurable_stateBandMembers N positions).comp (measurable_historyState origin horizon time)

theorem measurable_bandReference (origin horizon N time : ℕ) :
    Measurable (bandReference origin horizon N time) :=
  (measurable_stateBandReference N).comp (measurable_historyState origin horizon time)

theorem stateBandMembers_subset (N : ℕ) (positions : Finset ℕ) (state : ConstructionRuntime.State) :
    stateBandMembers N positions state ⊆ stateMembers state ∧ stateBandMembers N positions state ⊆ positions := by
  unfold stateBandMembers
  split
  · exact ⟨Finset.inter_subset_left, Finset.inter_subset_right⟩
  · exact ⟨Finset.empty_subset _, Finset.empty_subset _⟩

theorem stateBandMembers_mem {N : ℕ} {positions : Finset ℕ} {state : ConstructionRuntime.State}
    {index : ℕ} (h : index ∈ stateBandMembers N positions state) :
    inReferenceBand N state.physical.cursor ∧ state.phase = .height ∧ index ∈ state.selected ∧ index ∈ positions := by
  unfold stateBandMembers at h
  split at h
  · rename_i hband
    obtain ⟨hselected, hposition⟩ := Finset.mem_inter.mp h
    have hphase := stateMembers_nonempty ⟨index, hselected⟩
    simp only [stateMembers, hphase, ↓reduceIte] at hselected
    exact ⟨hband, hphase, hselected, hposition⟩
  · simp at h

theorem stateBandReference_bounds (N : ℕ) (state : ConstructionRuntime.State) :
    (1 / 2 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) ≤ stateBandReference N state ∧
      stateBandReference N state ≤ 2 * (N : ℝ) ^ (4 / 5 : ℝ) := by
  unfold stateBandReference
  split
  · assumption
  · have h := Real.rpow_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) (4 / 5 : ℝ)
    constructor <;> linarith

theorem firstHeightRequests_band (origin horizon N time : ℕ) (positions : Finset ℕ) :
    QueryMainGroups.FirstHeightRequests (runtimeDecision origin horizon)
      (bandMembers origin horizon N positions) (heightKey origin horizon) time := by
  intro index hindex sample hnonempty
  apply firstHeightRequests origin horizon time index hindex sample
  change (stateBandMembers N positions (run origin horizon index sample)).Nonempty at hnonempty
  exact hnonempty.mono (stateBandMembers_subset N positions _).1

theorem band_load_eq_actual (origin horizon N time : ℕ) (positions : Finset ℕ)
    (sample : AdaptiveQueries.Sample) :
    QueryMainGroups.requestedGroupLoad (runtimeDecision origin horizon)
      (bandMembers origin horizon N positions) (bandReference origin horizon N)
      (heightKey origin horizon) N time sample =
      MainGroups.groupLoad N (stateBandMembers N positions (run origin horizon time sample))
        (stateBandReference N (run origin horizon time sample))
        (AdaptiveQueries.nextMark (runtimePolicy origin horizon) time sample) :=
  QueryMainGroups.requestedGroupLoad_eq_nextMark _ _ _ _ (time + 1)
    (firstHeightRequests_band origin horizon N (time + 1) positions) N time (Nat.lt_succ_self _) sample

theorem band_load_eq_selected {origin horizon N time : ℕ} {positions : Finset ℕ}
    {sample : AdaptiveQueries.Sample} (hphase : (run origin horizon time sample).phase = .height)
    (hband : inReferenceBand N (run origin horizon time sample).physical.cursor) :
    QueryMainGroups.requestedGroupLoad (runtimeDecision origin horizon)
      (bandMembers origin horizon N positions) (bandReference origin horizon N)
      (heightKey origin horizon) N time sample =
      MainGroups.groupLoad N ((run origin horizon time sample).selected ∩ positions)
        ((run origin horizon time sample).physical.cursor : ℝ)
        (AdaptiveQueries.nextMark (runtimePolicy origin horizon) time sample) := by
  rw [band_load_eq_actual]
  simp only [stateBandMembers, stateBandReference, hband, ↓reduceIte, stateMembers, hphase]

theorem band_load_nonneg (origin horizon N time : ℕ) (positions : Finset ℕ)
    (sample : AdaptiveQueries.Sample) :
    0 ≤ QueryMainGroups.requestedGroupLoad (runtimeDecision origin horizon)
      (bandMembers origin horizon N positions) (bandReference origin horizon N)
      (heightKey origin horizon) N time sample := by
  rw [band_load_eq_actual]
  exact Finset.sum_nonneg (fun _ _ => Jobs.fractionalLoad_nonneg _ _ _)

end
end TailPacking.RuntimeMain
