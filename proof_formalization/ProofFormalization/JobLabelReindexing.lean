import ProofFormalization.ZeroQuotaReindexing

/-! Relabel finite jobs through an arbitrary quota-preserving equivalence,
while correcting the independently chosen finite slot enumerations. -/

namespace TailPacking.JobLabelReindexing

open BinAllocation MeasureTheory

noncomputable section

variable {Job OtherJob : Type*} [Fintype Job] [Fintype OtherJob]
  (relabel : Job ≃ OtherJob) (quota : Job → ℕ) (otherQuota : OtherJob → ℕ)
  (quota_eq : ∀ job, otherQuota (relabel job) = quota job)

include quota_eq

def jobCopiesEquiv : (Σ job : Job, Fin (quota job)) ≃ (Σ job : OtherJob, Fin (otherQuota job)) :=
  Equiv.sigmaCongr relabel (fun job => finCongr (quota_eq job).symm)

theorem sum_quota_relabel : (∑ job : Job, quota job) = ∑ job : OtherJob, otherQuota job := by
  have hcard := Fintype.card_congr (jobCopiesEquiv relabel quota otherQuota quota_eq)
  simpa only [Fintype.card_sigma, Fintype.card_fin] using hcard

theorem relabeled_capacity {capacity : ℕ} (hcapacity : (∑ job : Job, quota job) ≤ capacity) :
    (∑ job : OtherJob, otherQuota job) ≤ capacity := by
  rw [← sum_quota_relabel relabel quota otherQuota quota_eq]
  exact hcapacity

def slotCopiesEquiv (capacity : ℕ) : SlotCopies quota capacity ≃ SlotCopies otherQuota capacity :=
  Equiv.sumCongr (jobCopiesEquiv relabel quota otherQuota quota_eq)
    (finCongr (congrArg (fun used => capacity - used) (sum_quota_relabel relabel quota otherQuota quota_eq)))

theorem copyOwner_relabel (capacity : ℕ) (copy : SlotCopies quota capacity) :
    (BinLabels.copyOwner otherQuota capacity (slotCopiesEquiv relabel quota otherQuota quota_eq capacity copy)).map
      relabel.symm = BinLabels.copyOwner quota capacity copy := by
  cases copy with
  | inl copy =>
    change some (relabel.symm (relabel copy.1)) = some copy.1
    rw [Equiv.symm_apply_apply]
  | inr copy => rfl

def slotPermutation (capacity : ℕ) (hcapacity : (∑ job : Job, quota job) ≤ capacity) : Equiv.Perm (Fin capacity) :=
  ((BinAllocation.slotEquiv quota capacity hcapacity).trans
    (slotCopiesEquiv relabel quota otherQuota quota_eq capacity)).trans
      (BinAllocation.slotEquiv otherQuota capacity (relabeled_capacity relabel quota otherQuota quota_eq hcapacity)).symm

theorem slotPermutation_decodes (capacity : ℕ) (hcapacity : (∑ job : Job, quota job) ≤ capacity)
    (position : Fin capacity) :
    slotCopiesEquiv relabel quota otherQuota quota_eq capacity
      (BinAllocation.slotEquiv quota capacity hcapacity
        ((slotPermutation relabel quota otherQuota quota_eq capacity hcapacity).symm position)) =
      BinAllocation.slotEquiv otherQuota capacity
        (relabeled_capacity relabel quota otherQuota quota_eq hcapacity) position := by
  simp [slotPermutation]

theorem owner_reindexed (capacity : ℕ) (hcapacity : (∑ job : Job, quota job) ≤ capacity)
    (permutation : Equiv.Perm (Fin capacity)) (position : Fin capacity) :
    BinLabels.owner quota capacity hcapacity
      ((slotPermutation relabel quota otherQuota quota_eq capacity hcapacity).symm * permutation) position =
      (BinLabels.owner otherQuota capacity (relabeled_capacity relabel quota otherQuota quota_eq hcapacity)
        permutation position).map relabel.symm := by
  have h := copyOwner_relabel relabel quota otherQuota quota_eq capacity
    (BinAllocation.slotEquiv quota capacity hcapacity
      ((slotPermutation relabel quota otherQuota quota_eq capacity hcapacity).symm (permutation position)))
  rw [slotPermutation_decodes] at h
  exact h.symm

theorem exists_owner_reindexing (capacity : ℕ) (hcapacity : (∑ job : Job, quota job) ≤ capacity) :
    ∃ correction : Equiv.Perm (Fin capacity), ∀ permutation position,
      BinLabels.owner quota capacity hcapacity (correction.symm * permutation) position =
        (BinLabels.owner otherQuota capacity (relabeled_capacity relabel quota otherQuota quota_eq hcapacity)
          permutation position).map relabel.symm :=
  ⟨slotPermutation relabel quota otherQuota quota_eq capacity hcapacity,
    owner_reindexed relabel quota otherQuota quota_eq capacity hcapacity⟩

theorem sum_owner_observable (capacity : ℕ) (hcapacity : (∑ job : Job, quota job) ≤ capacity)
    {Value : Type*} [AddCommMonoid Value] (observable : (Fin capacity → Option Job) → Value) :
    (∑ permutation : Equiv.Perm (Fin capacity), observable (BinLabels.owner quota capacity hcapacity permutation)) =
      ∑ permutation : Equiv.Perm (Fin capacity), observable (fun position =>
        (BinLabels.owner otherQuota capacity (relabeled_capacity relabel quota otherQuota quota_eq hcapacity)
          permutation position).map relabel.symm) := by
  let correction := slotPermutation relabel quota otherQuota quota_eq capacity hcapacity
  calc
    _ = ∑ permutation : Equiv.Perm (Fin capacity), observable
        (BinLabels.owner quota capacity hcapacity (correction.symm * permutation)) :=
      (Equiv.sum_comp (Equiv.mulLeft correction.symm)
        (fun permutation => observable (BinLabels.owner quota capacity hcapacity permutation))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro permutation _
      apply congrArg observable
      funext position
      exact owner_reindexed relabel quota otherQuota quota_eq capacity hcapacity permutation position

theorem integral_owner_observable (capacity : ℕ) (hcapacity : (∑ job : Job, quota job) ≤ capacity)
    [MeasurableSpace (Equiv.Perm (Fin capacity))] [MeasurableSingletonClass (Equiv.Perm (Fin capacity))]
    (observable : (Fin capacity → Option Job) → ℝ) :
    (∫ permutation : Equiv.Perm (Fin capacity), observable (BinLabels.owner quota capacity hcapacity permutation)
      ∂(PMF.uniformOfFintype (Equiv.Perm (Fin capacity))).toMeasure) =
    ∫ permutation : Equiv.Perm (Fin capacity), observable (fun position =>
      (BinLabels.owner otherQuota capacity (relabeled_capacity relabel quota otherQuota quota_eq hcapacity)
        permutation position).map relabel.symm)
      ∂(PMF.uniformOfFintype (Equiv.Perm (Fin capacity))).toMeasure := by
  rw [BinAllocation.integral_uniform_fintype, BinAllocation.integral_uniform_fintype,
    sum_owner_observable relabel quota otherQuota quota_eq]

end

end TailPacking.JobLabelReindexing
