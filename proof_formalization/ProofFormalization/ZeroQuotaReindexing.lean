import ProofFormalization.BinLabels

/-! Removing zero-quota jobs preserves the actual labels after a fixed
permutation of numbered slots. Equal permutations need not give equal labels. -/

namespace TailPacking.ZeroQuotaReindexing

open BinAllocation MeasureTheory

noncomputable section

variable {Job : Type*} [Fintype Job] (supported : Job → Prop) [DecidablePred supported]
  (quota : Job → ℕ) (zeroOutside : ∀ job, ¬ supported job → quota job = 0)

include zeroOutside

omit [Fintype Job] in
/-- A distinguishable copy can only belong to a supported job. -/
theorem supported_of_copy (job : Job) (copy : Fin (quota job)) : supported job := by
  by_contra hnot
  have hz := zeroOutside job hnot
  have hlt := copy.isLt
  omega

/-- Remove exactly the empty fibers; every individual copy is retained. -/
def jobCopiesEquiv : (Σ job : Job, Fin (quota job)) ≃
    (Σ job : {job // supported job}, Fin (quota job.val)) where
  toFun copy := ⟨⟨copy.1, supported_of_copy supported quota zeroOutside copy.1 copy.2⟩, copy.2⟩
  invFun copy := ⟨copy.1.val, copy.2⟩
  left_inv copy := by cases copy; rfl
  right_inv copy := by rcases copy with ⟨⟨job, hjob⟩, index⟩; rfl

theorem sum_quota_restrict : (∑ job : Job, quota job) = ∑ job : {job // supported job}, quota job.val := by
  have hcard := Fintype.card_congr (jobCopiesEquiv supported quota zeroOutside)
  simpa only [Fintype.card_sigma, Fintype.card_fin] using hcard

theorem restricted_capacity {capacity : ℕ} (hcapacity : (∑ job : Job, quota job) ≤ capacity) :
    (∑ job : {job // supported job}, quota job.val) ≤ capacity := by
  rw [← sum_quota_restrict supported quota zeroOutside]
  exact hcapacity

/-- Main copies are identified by their same finite ordinal. The equality
of remaining capacities follows from the actual equality of quota sums. -/
def slotCopiesEquiv (capacity : ℕ) : SlotCopies quota capacity ≃
    SlotCopies (fun job : {job // supported job} => quota job.val) capacity :=
  Equiv.sumCongr (jobCopiesEquiv supported quota zeroOutside)
    (finCongr (congrArg (fun used => capacity - used) (sum_quota_restrict supported quota zeroOutside)))

theorem copyOwner_restrict (capacity : ℕ) (copy : SlotCopies quota capacity) :
    (BinLabels.copyOwner (fun job : {job // supported job} => quota job.val) capacity
      (slotCopiesEquiv supported quota zeroOutside capacity copy)).map Subtype.val =
        BinLabels.copyOwner quota capacity copy := by
  cases copy <;> rfl

/-- The correction permutation compares the two actual `slotEquiv`
enumerations, which are chosen independently by finite-cardinality choice. -/
def slotPermutation (capacity : ℕ) (hcapacity : (∑ job : Job, quota job) ≤ capacity) : Equiv.Perm (Fin capacity) :=
  ((BinAllocation.slotEquiv quota capacity hcapacity).trans
    (slotCopiesEquiv supported quota zeroOutside capacity)).trans
      (BinAllocation.slotEquiv (fun job : {job // supported job} => quota job.val) capacity
        (restricted_capacity supported quota zeroOutside hcapacity)).symm

theorem slotPermutation_decodes (capacity : ℕ) (hcapacity : (∑ job : Job, quota job) ≤ capacity)
    (position : Fin capacity) :
    slotCopiesEquiv supported quota zeroOutside capacity
      (BinAllocation.slotEquiv quota capacity hcapacity
        ((slotPermutation supported quota zeroOutside capacity hcapacity).symm position)) =
      BinAllocation.slotEquiv (fun job : {job // supported job} => quota job.val) capacity
        (restricted_capacity supported quota zeroOutside hcapacity) position := by
  simp [slotPermutation]

/-- Position-to-label convention: reindex the full permutation by
`slotPermutation.symm * permutation`, then forget subtype proofs. -/
theorem owner_reindexed (capacity : ℕ) (hcapacity : (∑ job : Job, quota job) ≤ capacity)
    (permutation : Equiv.Perm (Fin capacity)) (position : Fin capacity) :
    BinLabels.owner quota capacity hcapacity
      ((slotPermutation supported quota zeroOutside capacity hcapacity).symm * permutation) position =
    (BinLabels.owner (fun job : {job // supported job} => quota job.val) capacity
      (restricted_capacity supported quota zeroOutside hcapacity) permutation position).map Subtype.val := by
  have h := copyOwner_restrict supported quota zeroOutside capacity
    (BinAllocation.slotEquiv quota capacity hcapacity
      ((slotPermutation supported quota zeroOutside capacity hcapacity).symm (permutation position)))
  rw [slotPermutation_decodes] at h
  exact h.symm

/-- A single fixed correction works simultaneously for every permutation
and every physical position, including zero capacity and empty support. -/
theorem exists_owner_reindexing (capacity : ℕ) (hcapacity : (∑ job : Job, quota job) ≤ capacity) :
    ∃ correction : Equiv.Perm (Fin capacity), ∀ permutation position,
      BinLabels.owner quota capacity hcapacity (correction.symm * permutation) position =
        (BinLabels.owner (fun job : {job // supported job} => quota job.val) capacity
          (restricted_capacity supported quota zeroOutside hcapacity) permutation position).map Subtype.val :=
  ⟨slotPermutation supported quota zeroOutside capacity hcapacity,
    owner_reindexed supported quota zeroOutside capacity hcapacity⟩

/-- Any observable of the whole label configuration has the same finite
sum over permutations. This preserves dependencies between positions. -/
theorem sum_owner_observable (capacity : ℕ) (hcapacity : (∑ job : Job, quota job) ≤ capacity)
    {Value : Type*} [AddCommMonoid Value] (observable : (Fin capacity → Option Job) → Value) :
    (∑ permutation : Equiv.Perm (Fin capacity), observable (BinLabels.owner quota capacity hcapacity permutation)) =
      ∑ permutation : Equiv.Perm (Fin capacity), observable (fun position =>
        (BinLabels.owner (fun job : {job // supported job} => quota job.val) capacity
          (restricted_capacity supported quota zeroOutside hcapacity) permutation position).map Subtype.val) := by
  let correction := slotPermutation supported quota zeroOutside capacity hcapacity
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
      exact owner_reindexed supported quota zeroOutside capacity hcapacity permutation position

/-- The corresponding exact uniform averages for arbitrary real-valued
observables of all positions together. No independence is asserted. -/
theorem integral_owner_observable (capacity : ℕ) (hcapacity : (∑ job : Job, quota job) ≤ capacity)
    [MeasurableSpace (Equiv.Perm (Fin capacity))] [MeasurableSingletonClass (Equiv.Perm (Fin capacity))]
    (observable : (Fin capacity → Option Job) → ℝ) :
    (∫ permutation : Equiv.Perm (Fin capacity), observable (BinLabels.owner quota capacity hcapacity permutation)
      ∂(PMF.uniformOfFintype (Equiv.Perm (Fin capacity))).toMeasure) =
    ∫ permutation : Equiv.Perm (Fin capacity), observable (fun position =>
      (BinLabels.owner (fun job : {job // supported job} => quota job.val) capacity
        (restricted_capacity supported quota zeroOutside hcapacity) permutation position).map Subtype.val)
      ∂(PMF.uniformOfFintype (Equiv.Perm (Fin capacity))).toMeasure := by
  rw [BinAllocation.integral_uniform_fintype, BinAllocation.integral_uniform_fintype,
    sum_owner_observable supported quota zeroOutside]

end

end TailPacking.ZeroQuotaReindexing
