import ProofFormalization.ActualJobAllocation
import ProofFormalization.ProtocolMeasurability

/-! Measurability of the actual retained-window allocation formulas, including
empty windows and variable finite bin counts. -/

namespace TailPacking.AllocationMeasurability

open Set MeasureTheory PackingState Scheduling ProtocolMeasurability

noncomputable section

theorem measurableSet_nat_upperBound (bound : ℕ) :
    MeasurableSet {indices : Set ℕ | ∀ index ∈ indices, index ≤ bound} := by
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro index
  by_cases hle : index ≤ bound
  · simp only [hle, implies_true, Set.setOf_true]
    exact MeasurableSet.univ
  · simpa only [hle, imp_false] using measurableSet_notMem index

theorem nat_sSup_eq_succ_iff (indices : Set ℕ) (bound : ℕ) :
    sSup indices = bound + 1 ↔ bound + 1 ∈ indices ∧ ∀ index ∈ indices, index ≤ bound + 1 := by
  constructor
  · intro heq
    have hbounded : BddAbove indices := by
      by_contra h
      rw [Nat.sSup_of_not_bddAbove h] at heq
      omega
    have hnonempty : indices.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h] at heq
      simp at heq
    refine ⟨by simpa only [heq] using Nat.sSup_mem hnonempty hbounded, ?_⟩
    intro index hindex
    rw [← heq]
    exact le_csSup hbounded hindex
  · rintro ⟨hmem, hbound⟩
    exact IsGreatest.csSup_eq ⟨hmem, hbound⟩

theorem measurable_nat_sSup : Measurable (sSup : Set ℕ → ℕ) := by
  have hpositive : ∀ bound : ℕ, MeasurableSet {indices : Set ℕ | sSup indices = bound + 1} := by
    intro bound
    have heq : {indices : Set ℕ | sSup indices = bound + 1} =
        {indices | bound + 1 ∈ indices} ∩ {indices | ∀ index ∈ indices, index ≤ bound + 1} := by
      ext indices
      exact nat_sSup_eq_succ_iff indices bound
    rw [heq]
    exact (measurableSet_mem (bound + 1)).inter (measurableSet_nat_upperBound (bound + 1))
  apply measurable_to_countable'
  intro bound
  change MeasurableSet {indices : Set ℕ | sSup indices = bound}
  cases bound with
  | zero =>
      have heq : {indices : Set ℕ | sSup indices = 0} =
          (⋃ bound : ℕ, {indices | sSup indices = bound + 1})ᶜ := by
        ext indices
        simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iUnion]
        constructor
        · intro hzero ⟨bound, hbound⟩
          omega
        · intro hnot
          by_contra hzero
          obtain ⟨bound, hbound⟩ := Nat.exists_eq_succ_of_ne_zero hzero
          exact hnot ⟨bound, hbound⟩
      rw [heq]
      exact (MeasurableSet.iUnion hpositive).compl
  | succ bound => exact hpositive bound

@[fun_prop] theorem measurable_windowLeft : Measurable Bins.windowLeft :=
  Jobs.measurable_windowFirst

@[fun_prop] theorem measurable_windowRight : Measurable Bins.windowRight :=
  (measurable_nat_sSup.comp Jobs.measurable_admissible).add_const 1

@[fun_prop] theorem measurable_retainedWindow (m : ℕ) : Measurable (Bins.retainedWindow m) := by
  have hdiscrete : Measurable (fun bounds : ℕ × ℕ =>
      Bins.retainedIndices (Bins.binStart m) bounds.1 bounds.2) := Measurable.of_discrete
  exact hdiscrete.comp (measurable_windowLeft.prodMk measurable_windowRight)

@[fun_prop] theorem measurable_completeBins (m : ℕ) : Measurable (Bins.completeBins m) := by
  have hdiscrete : Measurable (fun bounds : ℕ × ℕ =>
      (Finset.range (bounds.2 + 1)).filter (fun bin =>
        bounds.1 ≤ Bins.binStart m bin ∧ Bins.binStart m (bin + 1) ≤ bounds.2)) := Measurable.of_discrete
  exact hdiscrete.comp (measurable_windowLeft.prodMk measurable_windowRight)

@[fun_prop] theorem measurable_retainedBinLength (m bin : ℕ) :
    Measurable (fun job : JobRecord => ActualJobAllocation.retainedBinLength m job bin) := by
  classical
  have htest : MeasurableSet {job : JobRecord | bin ∈ Bins.completeBins m job.height} :=
    ((measurable_completeBins m).comp measurable_job_height)
      ((Set.to_countable {bins : Finset ℕ | bin ∈ bins}).measurableSet)
  exact Measurable.ite htest measurable_const measurable_const

@[fun_prop] theorem measurable_prefixLength (m bin : ℕ) :
    Measurable (fun job : JobRecord =>
      WholeQuotas.prefixLength (ActualJobAllocation.retainedBinLength m job) bin) := by
  unfold WholeQuotas.prefixLength
  exact (Finset.range bin).measurable_sum (fun index _ => measurable_retainedBinLength m index)

@[fun_prop] theorem measurable_binCount : Measurable ActualJobAllocation.binCount :=
  ((measurable_windowRight.comp measurable_job_height).add_const 1)

@[fun_prop] theorem measurable_jobQuota (m bin : ℕ) :
    Measurable (fun input : JobRecord × ℝ => ActualJobAllocation.jobQuota m input.1 input.2 bin) := by
  unfold ActualJobAllocation.jobQuota WholeQuotas.quota Quotas.prefixQuota Quotas.scaledPrefix
  dsimp only
  have hdemand : Measurable (fun input : JobRecord × ℝ => (input.1.demand : ℝ)) :=
    Measurable.of_discrete.comp (measurable_job_demand.comp measurable_fst)
  have hbefore : Measurable (fun input : JobRecord × ℝ =>
      (WholeQuotas.prefixLength (ActualJobAllocation.retainedBinLength m input.1) bin : ℝ)) :=
    Measurable.of_discrete.comp ((measurable_prefixLength m bin).comp measurable_fst)
  have hafter : Measurable (fun input : JobRecord × ℝ =>
      (WholeQuotas.prefixLength (ActualJobAllocation.retainedBinLength m input.1) (bin + 1) : ℝ)) :=
    Measurable.of_discrete.comp ((measurable_prefixLength m (bin + 1)).comp measurable_fst)
  have htotalNat : Measurable (fun input : JobRecord × ℝ =>
      (Bins.retainedWindow m input.1.height).card) :=
    (Measurable.of_discrete : Measurable (Finset.card : Finset ℕ → ℕ)).comp
      ((measurable_retainedWindow m).comp (measurable_job_height.comp measurable_fst))
  have htotal : Measurable (fun input : JobRecord × ℝ =>
      ((Bins.retainedWindow m input.1.height).card : ℝ)) := Measurable.of_discrete.comp htotalNat
  exact (Measurable.of_discrete : Measurable Int.toNat).comp
    ((((hdemand.mul hafter).div htotal).add measurable_snd).floor.sub
      (((hdemand.mul hbefore).div htotal).add measurable_snd).floor)

def indexLabelCode : IndexLabel → ℕ
  | .unrevealed => 0
  | .main => 1
  | .inherited key => pieceCode key + 2

theorem indexLabelCode_injective : Function.Injective indexLabelCode := by
  intro left right heq
  cases left <;> cases right <;> simp only [indexLabelCode] at heq
  all_goals try omega
  all_goals try rfl
  congr 1
  apply pieceCode_injective
  omega

instance indexLabel_countable : Countable IndexLabel := indexLabelCode_injective.countable
instance indexLabel_measurableSpace : MeasurableSpace IndexLabel := ⊤

@[fun_prop] theorem measurable_assignment (m : ℕ) :
    Measurable (fun input : (ℕ → IndexLabel) × JobRecord × PieceId =>
      ActualJobAllocation.assignment input.1 m input.2.1 input.2.2) := by
  apply measurable_dynamic_finset_filter
  · exact (measurable_retainedWindow m).comp (measurable_job_height.comp measurable_snd.fst)
  · intro index
    exact measurableSet_eq_fun ((measurable_pi_apply index).comp measurable_fst)
      (Measurable.of_discrete.comp measurable_snd.snd)

@[fun_prop] theorem measurable_binAssignedIndices (m bin : ℕ) :
    Measurable (fun input : (ℕ → IndexLabel) × PieceId =>
      ActualJobAllocation.binAssignedIndices input.1 m bin input.2) := by
  apply measurable_fixed_finset_filter
  intro index
  exact measurableSet_eq_fun ((measurable_pi_apply index).comp measurable_fst)
    (Measurable.of_discrete.comp measurable_snd)

@[fun_prop] theorem measurable_retainedWindow_joint :
    Measurable (fun input : ℕ × ℝ => Bins.retainedWindow input.1 input.2) :=
  measurable_from_prod_countable_right measurable_retainedWindow

@[fun_prop] theorem measurable_completeBins_joint :
    Measurable (fun input : ℕ × ℝ => Bins.completeBins input.1 input.2) :=
  measurable_from_prod_countable_right measurable_completeBins

@[fun_prop] theorem measurable_jobQuota_joint :
    Measurable (fun input : (ℕ × ℕ) × JobRecord × ℝ =>
      ActualJobAllocation.jobQuota input.1.1 input.2.1 input.2.2 input.1.2) :=
  measurable_from_prod_countable_right (fun indices => measurable_jobQuota indices.1 indices.2)

@[fun_prop] theorem measurable_assignment_joint :
    Measurable (fun input : ℕ × (ℕ → IndexLabel) × JobRecord × PieceId =>
      ActualJobAllocation.assignment input.2.1 input.1 input.2.2.1 input.2.2.2) :=
  measurable_from_prod_countable_right measurable_assignment

@[fun_prop] theorem measurable_mainIndices (m bin : ℕ) :
    Measurable (fun label : ℕ → IndexLabel => LabelLedger.mainIndices label m bin) := by
  apply measurable_fixed_finset_filter
  intro index
  exact (measurable_pi_apply index : Measurable (fun label : ℕ → IndexLabel => label index))
    (measurableSet_singleton IndexLabel.main)

@[fun_prop] theorem measurable_reveal_fixed (m bin : ℕ) :
    Measurable (fun input : (ℕ → IndexLabel) ×
        (Fin (Bins.binLength (Bins.binStart m bin)) → IndexLabel) =>
      LabelLedger.reveal input.1 m bin input.2) := by
  apply measurable_pi_iff.mpr
  intro index
  by_cases hinside : Bins.binStart m bin ≤ index ∧
      index < Bins.binStart m bin + Bins.binLength (Bins.binStart m bin)
  · simpa only [LabelLedger.reveal, dif_pos hinside] using
      ((measurable_pi_apply (⟨index - Bins.binStart m bin, by omega⟩ :
        Fin (Bins.binLength (Bins.binStart m bin)))).comp measurable_snd)
  · simpa only [LabelLedger.reveal, dif_neg hinside] using
      ((measurable_pi_apply index).comp measurable_fst : Measurable
        (fun input : (ℕ → IndexLabel) × (Fin (Bins.binLength (Bins.binStart m bin)) → IndexLabel) =>
          input.1 index))

end
end TailPacking.AllocationMeasurability
