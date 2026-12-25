import ProofFormalization.RuntimeSelectionData
import ProofFormalization.RuntimeCache
import ProofFormalization.ActivationSelection

/-! Actual rows start only assigned jobs, and main reservations use cached bins. -/

namespace TailPacking.ConstructionRuntime

open Set PackingState Scheduling

noncomputable section
set_option maxHeartbeats 800000

attribute [local irreducible] Bins.binStart Bins.binLength

theorem finishSplit_startedAssigned {origin : ℕ} {state : State}
    (h : state.physical.registry.StartedAssigned) (hselection : SelectionData origin state)
    (hphase : state.phase = .split) (mark : ℝ) :
    (finishSplit state mark).physical.registry.StartedAssigned := by
  cases hrow : state.row with
  | none => simpa only [finishSplit, hrow, fail] using h
  | some row =>
    cases hparent : state.parent with
    | some key =>
      simp only [finishSplit, hrow, hparent]
      exact Physical.State.commitInherited_startedAssigned h key row
        (hselection.inherited (Or.inr hphase) key row hparent hrow) _ _ _
    | none =>
      by_cases hfit : row.H ≤ (state.physical.geometry.rectangles .primary).longSide
      · simp only [finishSplit, hrow, hparent, dif_pos hfit]
        exact Physical.State.commitMain_startedAssigned h row hfit _ _ _ _
      · simpa only [finishSplit, hrow, hparent, dif_neg hfit, fail] using h

theorem step_startedAssigned {origin : ℕ} (horizon : ℕ) (state : State)
    (reply : QueryMachine.Reply) (h : state.physical.registry.StartedAssigned)
    (hselection : SelectionData origin state) :
    (step origin horizon state reply).physical.registry.StartedAssigned := by
  classical
  cases hphase : state.phase <;> simp only [step, hphase]
  case split => exact finishSplit_startedAssigned h hselection hphase _
  all_goals try simp only [finishQuotas, finishPermutation, cacheBad, checkLoads, checkAllocation,
    chooseMain, chooseInherited, selectRow, finishHeight, prepareSplit, prepareQuota, fail]
  all_goals repeat' split
  all_goals first | exact h | exact Physical.State.commitAssignment_startedAssigned h _ _

theorem run_startedAssigned {origin : ℕ} (horigin : 1 ≤ origin) (horizon time : ℕ)
    (sample : AdaptiveQueries.Sample) :
    (run origin horizon time sample).physical.registry.StartedAssigned := by
  induction time with
  | zero => exact Registry.empty_startedAssigned origin
  | succ time ih =>
    have hs := run_selectionData horigin horizon time sample
    unfold run
    rw [QueryMachine.machineState_succ]
    exact step_startedAssigned horizon _ _ ih hs

def MainReservedCached (origin : ℕ) (state : State) : Prop :=
  state.physical.mainReserved ⊆ LabelLedger.cachedPositions origin state.cached

theorem finishSplit_mainReserved_cached {origin : ℕ} {state : State}
    (h : MainReservedCached origin state) (hselection : SelectionData origin state)
    (hphase : state.phase = .split) (mark : ℝ) :
    MainReservedCached origin (finishSplit state mark) := by
  cases hrow : state.row with
  | none => simpa only [finishSplit, hrow, fail] using h
  | some row =>
    cases hparent : state.parent with
    | some key => simpa only [finishSplit, hrow, hparent, Physical.State.commitInherited] using h
    | none =>
      by_cases hfit : row.H ≤ (state.physical.geometry.rectangles .primary).longSide
      · simp only [finishSplit, hrow, hparent, dif_pos hfit, MainReservedCached, Physical.State.commitMain]
        apply Finset.union_subset h
        intro index hindex
        have hmain := hselection.main (Or.inr hphase) hparent row hrow
        rw [hmain.1] at hindex
        exact LabelLedger.mem_cachedPositions.mpr (hmain.2 index hindex).2
      · simpa only [finishSplit, hrow, hparent, dif_neg hfit, fail] using h

theorem step_mainReserved_cached {origin : ℕ} (horizon : ℕ) (state : State)
    (reply : QueryMachine.Reply) (h : MainReservedCached origin state)
    (hselection : SelectionData origin state) :
    MainReservedCached origin (step origin horizon state reply) := by
  classical
  cases hphase : state.phase <;> simp only [step, hphase]
  case split => exact finishSplit_mainReserved_cached h hselection hphase _
  all_goals try simp only [finishQuotas, finishPermutation, cacheBad, checkLoads, checkAllocation,
    chooseMain, chooseInherited, selectRow, finishHeight, prepareSplit, prepareQuota, fail]
  all_goals repeat' split
  all_goals first | exact h | exact h.trans (LabelLedger.cachedPositions_mono (Finset.subset_insert _ _))

theorem run_mainReserved_cached {origin : ℕ} (horigin : 1 ≤ origin) (horizon time : ℕ)
    (sample : AdaptiveQueries.Sample) : MainReservedCached origin (run origin horizon time sample) := by
  induction time with
  | zero => exact Finset.empty_subset _
  | succ time ih =>
    have hs := run_selectionData horigin horizon time sample
    unfold run
    rw [QueryMachine.machineState_succ]
    exact step_mainReserved_cached horizon _ _ ih hs

theorem finishPermutation_mainLabels_eq {origin : ℕ} (horigin : 1 ≤ origin) {state : State}
    (h : MainReservedCached origin state) (huncached : state.currentBin ∉ state.cached)
    (mark : ℝ) : ∀ index ∈ state.physical.mainReserved,
    (finishPermutation origin state mark).physical.labels index = state.physical.labels index := by
  cases heval : BinRevelation.evaluate state.poolRegistry origin state.currentBin state.quotaMarks (unitMark mark) with
  | none => intro index _; simp only [finishPermutation, heval, cacheBad]
  | some labels =>
    intro index hindex
    simp only [finishPermutation, heval]
    exact LabelLedger.reveal_eq_on_cached horigin state.physical.labels state.cached state.currentBin
      huncached labels (h hindex)

theorem run_finishPermutation_mainLabels_eq {origin : ℕ} (horigin : 1 ≤ origin)
    (horizon time : ℕ) (sample : AdaptiveQueries.Sample)
    (hphase : (run origin horizon time sample).phase = .permutation) (mark : ℝ) :
    ∀ index ∈ (run origin horizon time sample).physical.mainReserved,
      (finishPermutation origin (run origin horizon time sample) mark).physical.labels index =
        (run origin horizon time sample).physical.labels index :=
  finishPermutation_mainLabels_eq horigin (run_mainReserved_cached horigin horizon time sample)
    (run_uncachedBin origin horizon time sample (Or.inr hphase)) mark

end
end TailPacking.ConstructionRuntime
