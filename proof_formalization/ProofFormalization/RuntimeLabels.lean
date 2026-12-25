import ProofFormalization.RuntimeMetadata

/-! The actual program always maintains the proved density of main labels.
Provisional main labels are distinct from certificate availability, which is
checked by the runtime before use. -/

namespace TailPacking.ConstructionRuntime

open Set PackingState Scheduling

noncomputable section

def RegularLabels (m : ℕ) (state : State) : Prop :=
  LabelLedger.Dense state.physical.labels m ∧ ∀ i, state.physical.labels i ≠ .unrevealed

theorem initial_regularLabels (m : ℕ) : RegularLabels m (initial m) := by
  refine ⟨LabelLedger.initial_dense m, ?_⟩
  intro i
  simp [initial, Physical.State.initial]

theorem finishPermutation_regularLabels {m : ℕ} (hm : 1 ≤ m) {state : State}
    (h : RegularLabels m state) (mark : ℝ) : RegularLabels m (finishPermutation m state mark) := by
  classical
  by_cases hgood : BinRevelation.Good state.poolRegistry m state.currentBin state.quotaMarks
  · simp only [finishPermutation, BinRevelation.evaluate, dif_pos hgood]
    refine ⟨LabelLedger.reveal_dense hm h.1 state.currentBin _
      (BinRevelation.labels_density _ _ _ _ hgood _), ?_⟩
    intro i
    change LabelLedger.reveal state.physical.labels m state.currentBin _ i ≠ .unrevealed
    unfold LabelLedger.reveal
    split
    · exact BinRevelation.labels_ne_unrevealed _ _ _ _ hgood _ _
    · exact h.2 i
  · simpa only [finishPermutation, BinRevelation.evaluate, dif_neg hgood, cacheBad] using h

theorem finishSplit_labels (state : State) (mark : ℝ) :
    (finishSplit state mark).physical.labels = state.physical.labels := by
  cases hrow : state.row with
  | none => simp [finishSplit, hrow, fail]
  | some row =>
    cases hparent : state.parent with
    | some key => simp [finishSplit, hrow, hparent, Physical.State.commitInherited]
    | none =>
      by_cases hfit : row.H ≤ (state.physical.geometry.rectangles .primary).longSide
      all_goals simp [finishSplit, hrow, hparent, hfit, Physical.State.commitMain, fail]

theorem step_regularLabels {m : ℕ} (hm : 1 ≤ m) (horizon : ℕ) (state : State)
    (reply : QueryMachine.Reply) (h : RegularLabels m state) :
    RegularLabels m (step m horizon state reply) := by
  classical
  cases hphase : state.phase <;> simp only [step, hphase]
  case permutation => exact finishPermutation_regularLabels hm h _
  case split =>
    unfold RegularLabels
    rw [finishSplit_labels]
    exact h
  all_goals try simp only [finishQuotas, cacheBad, checkLoads, checkAllocation, chooseMain, chooseInherited,
    selectRow, finishHeight, prepareSplit, prepareQuota, fail]
  all_goals repeat' split
  all_goals exact h

theorem run_regularLabels {m : ℕ} (hm : 1 ≤ m) (horizon time : ℕ) (sample : AdaptiveQueries.Sample) :
    RegularLabels m (run m horizon time sample) := by
  induction time with
  | zero => exact initial_regularLabels m
  | succ time ih =>
    unfold run
    rw [QueryMachine.machineState_succ]
    exact step_regularLabels hm horizon _ _ ih

theorem run_denseMainPositions {m : ℕ} (hm : 1 ≤ m) (horizon time : ℕ)
    (sample : AdaptiveQueries.Sample) :
    MainRows.DenseMainPositions {i | (run m horizon time sample).physical.labels i = .main} m :=
  LabelLedger.dense_main_set (run_regularLabels hm horizon time sample).1

end

end TailPacking.ConstructionRuntime
