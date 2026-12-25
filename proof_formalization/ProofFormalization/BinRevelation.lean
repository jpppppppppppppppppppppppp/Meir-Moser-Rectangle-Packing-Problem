import ProofFormalization.ActivationSelection
import ProofFormalization.FiniteSampling
import ProofFormalization.AllocationMeasurability

/-!
# Evaluating a real whole-bin certificate

The finite input pool is computed from the registered records and complete
windows. Quotas use one stored mark per job. Only a bin passing the actual
occupancy test has a permutation interpreted as labels.
-/

namespace TailPacking.BinRevelation

open Set PackingState Scheduling

noncomputable section

def pool (registry : Registry) (m b : ℕ) : Finset PieceId :=
  registry.registered.filter (fun key => b ∈ Bins.completeBins m (registry.records key).height)

def quota (registry : Registry) (m b : ℕ) (marks : PieceId → ℝ) (key : PieceId) : ℕ :=
  ActualJobAllocation.jobQuota m (registry.records key) (marks key) b

def occupancy (registry : Registry) (m b : ℕ) (marks : PieceId → ℝ) : ℕ :=
  ∑ key ∈ pool registry m b, quota registry m b marks key

def Good (registry : Registry) (m b : ℕ) (marks : PieceId → ℝ) : Prop :=
  (occupancy registry m b marks : ℝ) ≤ (9 / 10 : ℝ) * Bins.binLength (Bins.binStart m b)

theorem capacity_of_good {registry : Registry} {m b : ℕ} {marks : PieceId → ℝ}
    (h : Good registry m b marks) :
    (∑ key : ↥(pool registry m b), quota registry m b marks key) ≤ Bins.binLength (Bins.binStart m b) := by
  have hsum : (∑ key : ↥(pool registry m b), quota registry m b marks key) =
      occupancy registry m b marks := by
    exact Finset.sum_attach _ _
  rw [hsum]
  have hreal : (occupancy registry m b marks : ℝ) ≤ Bins.binLength (Bins.binStart m b) := by
    unfold Good at h
    nlinarith [Nat.cast_nonneg (Bins.binLength (Bins.binStart m b)) (α := ℝ)]
  exact_mod_cast hreal

def labels (registry : Registry) (m b : ℕ) (marks : PieceId → ℝ)
    (h : Good registry m b marks) (permutation : Equiv.Perm (Fin (Bins.binLength (Bins.binStart m b))))
    (position : Fin (Bins.binLength (Bins.binStart m b))) : IndexLabel :=
  LabelLedger.inheritedLabel
    ((BinLabels.owner (fun key : ↥(pool registry m b) => quota registry m b marks key)
      (Bins.binLength (Bins.binStart m b)) (capacity_of_good h) permutation position).map Subtype.val)

def evaluate (registry : Registry) (m b : ℕ) (marks : PieceId → ℝ) (permutationMark : ℝ) :
    Option (Fin (Bins.binLength (Bins.binStart m b)) → IndexLabel) := by
  classical
  exact if h : Good registry m b marks then
    some (labels registry m b marks h (FiniteSampling.samplePermutation _ permutationMark)) else none

theorem evaluate_none_iff (registry : Registry) (m b : ℕ) (marks : PieceId → ℝ) (mark : ℝ) :
    evaluate registry m b marks mark = none ↔ ¬ Good registry m b marks := by
  unfold evaluate
  split_ifs <;> simp_all

theorem labels_ne_unrevealed (registry : Registry) (m b : ℕ) (marks : PieceId → ℝ)
    (h : Good registry m b marks) (permutation : Equiv.Perm (Fin (Bins.binLength (Bins.binStart m b))))
    (position : Fin (Bins.binLength (Bins.binStart m b))) :
    labels registry m b marks h permutation position ≠ .unrevealed := by
  unfold labels
  cases (BinLabels.owner (fun key : ↥(pool registry m b) => quota registry m b marks key)
    (Bins.binLength (Bins.binStart m b)) (capacity_of_good h) permutation position) <;>
    simp [LabelLedger.inheritedLabel]

theorem labels_density (registry : Registry) (m b : ℕ) (marks : PieceId → ℝ)
    (h : Good registry m b marks) (permutation : Equiv.Perm (Fin (Bins.binLength (Bins.binStart m b)))) :
    (1 / 10 : ℝ) * Bins.binLength (Bins.binStart m b) ≤
      (Finset.univ.filter (fun position => labels registry m b marks h permutation position = .main)).card := by
  apply LabelLedger.actual_bin_labels_density
  have hsum : (∑ key : ↥(pool registry m b), (quota registry m b marks key : ℝ)) =
      (occupancy registry m b marks : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    exact Finset.sum_attach _ _
  rw [hsum]
  exact h

theorem labels_inherited_pool (registry : Registry) (m b : ℕ) (marks : PieceId → ℝ)
    (h : Good registry m b marks) (permutation : Equiv.Perm (Fin (Bins.binLength (Bins.binStart m b))))
    (position : Fin (Bins.binLength (Bins.binStart m b))) (key : PieceId)
    (hlabel : labels registry m b marks h permutation position = .inherited key) :
    key ∈ pool registry m b := by
  unfold labels at hlabel
  cases howner : (BinLabels.owner (fun key : ↥(pool registry m b) => quota registry m b marks key)
    (Bins.binLength (Bins.binStart m b)) (capacity_of_good h) permutation position) with
  | none => simp [howner, LabelLedger.inheritedLabel] at hlabel
  | some job =>
    have heq : job.val = key := by simpa only [howner, Option.map_some,
      LabelLedger.inheritedLabel, IndexLabel.inherited.injEq] using hlabel
    rw [← heq]
    exact job.property

theorem labels_inherited_retained (registry : Registry) (m b : ℕ) (hm : 1 ≤ m) (marks : PieceId → ℝ)
    (h : Good registry m b marks) (permutation : Equiv.Perm (Fin (Bins.binLength (Bins.binStart m b))))
    (position : Fin (Bins.binLength (Bins.binStart m b))) (key : PieceId)
    (hlabel : labels registry m b marks h permutation position = .inherited key) :
    key ∈ registry.registered ∧ Bins.binStart m b + position ∈ Bins.retainedWindow m (registry.records key).height := by
  have hpool := Finset.mem_filter.mp (labels_inherited_pool registry m b marks h permutation position key hlabel)
  refine ⟨hpool.1, ?_⟩
  rw [← Bins.completeBins_biUnion_eq_retainedWindow m hm (registry.records key).height]
  apply Finset.mem_biUnion.mpr
  refine ⟨b, hpool.2, ?_⟩
  rw [Finset.mem_Ico, Bins.binStart]
  have hpos := position.isLt
  exact ⟨by omega, by omega⟩

theorem reveal_labelSources {registry : Registry} {old : ℕ → IndexLabel} {m : ℕ}
    (hm : 1 ≤ m) (hold : registry.LabelSources old m) (b : ℕ) (marks : PieceId → ℝ)
    (h : Good registry m b marks) (permutation : Equiv.Perm (Fin (Bins.binLength (Bins.binStart m b)))) :
    registry.LabelSources (LabelLedger.reveal old m b (labels registry m b marks h permutation)) m := by
  intro i key hlabel
  by_cases hi : i ∈ LabelLedger.indices m b
  · have hib := Finset.mem_Ico.mp hi
    rw [Bins.binStart] at hib
    let position : Fin (Bins.binLength (Bins.binStart m b)) := ⟨i - Bins.binStart m b, by omega⟩
    have heq : Bins.binStart m b + position = i := by dsimp [position]; omega
    rw [← heq, LabelLedger.reveal_at_slot] at hlabel
    simpa only [heq] using labels_inherited_retained registry m b hm marks h permutation position key hlabel
  · rw [LabelLedger.reveal_outside old m b _ hi] at hlabel
    exact hold i key hlabel

theorem reveal_assigned_card (registry : Registry) (old : ℕ → IndexLabel) (m b : ℕ)
    (marks : PieceId → ℝ) (h : Good registry m b marks)
    (permutation : Equiv.Perm (Fin (Bins.binLength (Bins.binStart m b))))
    (key : PieceId) (hkey : key ∈ pool registry m b) :
    (ActualJobAllocation.binAssignedIndices
      (LabelLedger.reveal old m b (labels registry m b marks h permutation)) m b key).card =
      ActualJobAllocation.jobQuota m (registry.records key) (marks key) b := by
  exact ActualJobAllocation.actual_bin_assigned_card _ m b
    (fun key : ↥(pool registry m b) => quota registry m b marks key)
    (capacity_of_good h) permutation Subtype.val Subtype.val_injective ⟨key, hkey⟩
    (fun position => LabelLedger.reveal_at_slot old m b _ position)

theorem pool_empty_occupancy (registry : Registry) (m b : ℕ) (marks : PieceId → ℝ)
    (hpool : pool registry m b = ∅) : occupancy registry m b marks = 0 := by
  simp [occupancy, hpool]

theorem pool_empty_good (registry : Registry) (m b : ℕ) (marks : PieceId → ℝ)
    (hpool : pool registry m b = ∅) : Good registry m b marks := by
  unfold Good
  rw [pool_empty_occupancy registry m b marks hpool]
  simp only [Nat.cast_zero]
  positivity

end

end TailPacking.BinRevelation
