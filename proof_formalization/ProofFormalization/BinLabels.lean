import ProofFormalization.WholeAllocation
import ProofFormalization.Scheduling

/-!
# Actual labels read from a bin permutation

The convention is position-to-label: the permutation is evaluated at the
physical slot, then the numbered distinguishable copy is decoded. Assignment
embeddings therefore use the inverse permutation, as verified below.
-/

namespace TailPacking.BinLabels

open Function

noncomputable section

def copyOwner {Job : Type*} [Fintype Job] (quota : Job → ℕ) (capacity : ℕ) :
    BinAllocation.SlotCopies quota capacity → Option Job
  | .inl copy => some copy.1
  | .inr _ => none

def owner {Job : Type*} [Fintype Job] (quota : Job → ℕ) (capacity : ℕ)
    (hcapacity : (∑ r, quota r) ≤ capacity) (permutation : Equiv.Perm (Fin capacity))
    (position : Fin capacity) : Option Job :=
  copyOwner quota capacity (BinAllocation.slotEquiv quota capacity hcapacity (permutation position))

def assignedPositions {Job : Type*} [Fintype Job] (quota : Job → ℕ) (capacity : ℕ)
    (hcapacity : (∑ r, quota r) ≤ capacity) (permutation : Equiv.Perm (Fin capacity))
    (job : Job) : Finset (Fin capacity) := by
  classical
  exact Finset.univ.filter (fun position => owner quota capacity hcapacity permutation position = some job)

theorem owner_assigned_copy {Job : Type*} [Fintype Job] (quota : Job → ℕ) (capacity : ℕ)
    (hcapacity : (∑ r, quota r) ≤ capacity) (permutation : Equiv.Perm (Fin capacity))
    (job : Job) (copy : Fin (quota job)) :
    owner quota capacity hcapacity permutation
      (permutation.symm (BinAllocation.allocatedSlot quota capacity hcapacity job copy)) = some job := by
  simp [owner, BinAllocation.allocatedSlot, copyOwner]

theorem owner_eq_some_iff {Job : Type*} [Fintype Job] (quota : Job → ℕ) (capacity : ℕ)
    (hcapacity : (∑ r, quota r) ≤ capacity) (permutation : Equiv.Perm (Fin capacity))
    (job : Job) (position : Fin capacity) :
    owner quota capacity hcapacity permutation position = some job ↔
      ∃ copy : Fin (quota job),
        permutation.symm (BinAllocation.allocatedSlot quota capacity hcapacity job copy) = position := by
  constructor
  · intro howner
    cases hcopy : BinAllocation.slotEquiv quota capacity hcapacity (permutation position) with
    | inl copy =>
        have hjob : copy.1 = job := by
          simpa only [owner, hcopy, copyOwner, Option.some.injEq] using howner
        rcases copy with ⟨key, copy⟩
        dsimp at hjob
        subst key
        refine ⟨copy, ?_⟩
        apply permutation.injective
        simp only [Equiv.apply_symm_apply]
        apply (BinAllocation.slotEquiv quota capacity hcapacity).injective
        simpa only [BinAllocation.allocatedSlot, Equiv.apply_symm_apply] using hcopy.symm
    | inr main =>
        simp only [owner, hcopy, copyOwner] at howner
        contradiction
  · rintro ⟨copy, rfl⟩
    exact owner_assigned_copy quota capacity hcapacity permutation job copy

theorem assignedPositions_eq_embedding {Job : Type*} [Fintype Job] (quota : Job → ℕ) (capacity : ℕ)
    (hcapacity : (∑ r, quota r) ≤ capacity) (permutation : Equiv.Perm (Fin capacity))
    (job : Job) :
    assignedPositions quota capacity hcapacity permutation job =
      Finset.univ.map ((Embedding.sigmaMk job).trans
        (WholeAllocation.permutedSlotEmbedding quota capacity hcapacity permutation.symm)) := by
  classical
  ext position
  simp only [assignedPositions, Finset.mem_filter, Finset.mem_univ, true_and,
    owner_eq_some_iff, Finset.mem_map]
  rfl

theorem assignedPositions_card {Job : Type*} [Fintype Job] (quota : Job → ℕ) (capacity : ℕ)
    (hcapacity : (∑ r, quota r) ≤ capacity) (permutation : Equiv.Perm (Fin capacity)) (job : Job) :
    (assignedPositions quota capacity hcapacity permutation job).card = quota job := by
  rw [assignedPositions_eq_embedding]
  simp

theorem assignedPositions_disjoint {Job : Type*} [Fintype Job] (quota : Job → ℕ) (capacity : ℕ)
    (hcapacity : (∑ r, quota r) ≤ capacity) (permutation : Equiv.Perm (Fin capacity))
    {job other : Job} (hne : job ≠ other) :
    Disjoint (assignedPositions quota capacity hcapacity permutation job)
      (assignedPositions quota capacity hcapacity permutation other) := by
  classical
  apply Finset.disjoint_left.mpr
  intro position hj ho
  have h₁ := (Finset.mem_filter.mp hj).2
  have h₂ := (Finset.mem_filter.mp ho).2
  exact hne (Option.some.inj (h₁.symm.trans h₂))

def mainPositions {Job : Type*} [Fintype Job] (quota : Job → ℕ) (capacity : ℕ)
    (hcapacity : (∑ r, quota r) ≤ capacity) (permutation : Equiv.Perm (Fin capacity)) :
    Finset (Fin capacity) := by
  classical
  exact Finset.univ.filter (fun position => owner quota capacity hcapacity permutation position = none)

theorem owner_eq_none_iff {Job : Type*} [Fintype Job] (quota : Job → ℕ) (capacity : ℕ)
    (hcapacity : (∑ r, quota r) ≤ capacity) (permutation : Equiv.Perm (Fin capacity))
    (position : Fin capacity) :
    owner quota capacity hcapacity permutation position = none ↔
      ∃ copy : Fin (capacity - ∑ r, quota r),
        WholeAllocation.mainSlotEmbedding quota capacity hcapacity permutation.symm copy = position := by
  constructor
  · intro howner
    cases hcopy : BinAllocation.slotEquiv quota capacity hcapacity (permutation position) with
    | inl copy =>
        simp only [owner, hcopy, copyOwner] at howner
        contradiction
    | inr main =>
        refine ⟨main, ?_⟩
        apply permutation.injective
        change permutation (permutation.symm _) = _
        rw [Equiv.apply_symm_apply]
        exact (BinAllocation.slotEquiv quota capacity hcapacity).symm_apply_eq.mpr hcopy.symm
  · rintro ⟨copy, rfl⟩
    simp [owner, WholeAllocation.mainSlotEmbedding, copyOwner]

theorem mainPositions_eq_mainSlots {Job : Type*} [Fintype Job] (quota : Job → ℕ) (capacity : ℕ)
    (hcapacity : (∑ r, quota r) ≤ capacity) (permutation : Equiv.Perm (Fin capacity)) :
    mainPositions quota capacity hcapacity permutation =
      WholeAllocation.mainSlots quota capacity hcapacity permutation.symm := by
  classical
  ext position
  simp only [mainPositions, Finset.mem_filter, Finset.mem_univ, true_and, owner_eq_none_iff,
    WholeAllocation.mainSlots, Finset.mem_map]

theorem mainPositions_card {Job : Type*} [Fintype Job] (quota : Job → ℕ) (capacity : ℕ)
    (hcapacity : (∑ r, quota r) ≤ capacity) (permutation : Equiv.Perm (Fin capacity)) :
    (mainPositions quota capacity hcapacity permutation).card = capacity - ∑ r, quota r := by
  rw [mainPositions_eq_mainSlots, WholeAllocation.mainSlots_card]

theorem mainPositions_density {Job : Type*} [Fintype Job] (quota : Job → ℕ) (capacity : ℕ)
    (hcapacity : (∑ r, quota r) ≤ capacity) (permutation : Equiv.Perm (Fin capacity))
    (hoccupancy : (∑ r, (quota r : ℝ)) ≤ (9 / 10 : ℝ) * capacity) :
    (1 / 10 : ℝ) * capacity ≤ (mainPositions quota capacity hcapacity permutation).card := by
  rw [mainPositions_card, Nat.cast_sub hcapacity, Nat.cast_sum]
  linarith

end

end TailPacking.BinLabels
