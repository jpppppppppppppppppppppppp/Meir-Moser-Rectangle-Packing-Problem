import ProofFormalization.BinAllocation
import ProofFormalization.BinWindows

/-!
# Complete assignments across several bins

Temporary copies are retained until an actual injection into integer tile
indices has been constructed. An arbitrary valid permutation in each bin
preserves this injection, including when some demands or bins are empty.
-/

namespace TailPacking.WholeAllocation

open Function

noncomputable section

def permutedSlotEmbedding {Job : Type*} [Fintype Job] (quota : Job → ℕ)
    (capacity : ℕ) (hcapacity : (∑ r, quota r) ≤ capacity)
    (permutation : Equiv.Perm (Fin capacity)) : (Σ r : Job, Fin (quota r)) ↪ Fin capacity :=
  ⟨fun x => permutation (BinAllocation.allocatedSlot quota capacity hcapacity x.1 x.2),
    permutation.injective.comp (BinAllocation.allocatedSlot_injective quota capacity hcapacity)⟩

def globalSlotEmbedding {Bin Job : Type*} [Fintype Job]
    (quota : Bin → Job → ℕ) (capacity : Bin → ℕ)
    (hcapacity : ∀ b, (∑ r, quota b r) ≤ capacity b)
    (permutation : ∀ b, Equiv.Perm (Fin (capacity b))) :
    (Σ b : Bin, Σ r : Job, Fin (quota b r)) ↪ Σ b : Bin, Fin (capacity b) :=
  Embedding.sigmaMap (Embedding.refl Bin)
    (fun b => permutedSlotEmbedding (quota b) (capacity b) (hcapacity b) (permutation b))

def jobCopyEquiv {Bin Job : Type*} [Fintype Bin]
    (quota : Bin → Job → ℕ) (demand : Job → ℕ)
    (htotal : ∀ r, (∑ b, quota b r) = demand r) (r : Job) :
    Fin (demand r) ≃ Σ b : Bin, Fin (quota b r) :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_sigma, Fintype.card_fin, htotal])

def exchangeJobAndBin {Bin Job : Type*} (quota : Bin → Job → ℕ) :
    (Σ r : Job, Σ b : Bin, Fin (quota b r)) ≃ Σ b : Bin, Σ r : Job, Fin (quota b r) where
  toFun x := ⟨x.2.1, ⟨x.1, x.2.2⟩⟩
  invFun x := ⟨x.2.1, ⟨x.1, x.2.2⟩⟩
  left_inv := by rintro ⟨r, b, j⟩; rfl
  right_inv := by rintro ⟨b, r, j⟩; rfl

/-- All jobs simultaneously receive their exact demands, with no duplicated
integer index anywhere in the pool. `numbering` expresses the disjointness
of the actual integer bins, not independence of random positions. -/
def assignedIndexEmbedding {Bin Job : Type*} [Fintype Bin] [Fintype Job]
    (quota : Bin → Job → ℕ) (capacity : Bin → ℕ) (demand : Job → ℕ)
    (hcapacity : ∀ b, (∑ r, quota b r) ≤ capacity b)
    (htotal : ∀ r, (∑ b, quota b r) = demand r)
    (permutation : ∀ b, Equiv.Perm (Fin (capacity b)))
    (numbering : (Σ b : Bin, Fin (capacity b)) ↪ ℕ) :
    (Σ r : Job, Fin (demand r)) ↪ ℕ :=
  ((Equiv.sigmaCongrRight (jobCopyEquiv quota demand htotal)).toEmbedding.trans
    (exchangeJobAndBin quota).toEmbedding).trans
    ((globalSlotEmbedding quota capacity hcapacity permutation).trans numbering)

theorem assigned_indices_distinct {Bin Job : Type*} [Fintype Bin] [Fintype Job]
    (quota : Bin → Job → ℕ) (capacity : Bin → ℕ) (demand : Job → ℕ)
    (hcapacity : ∀ b, (∑ r, quota b r) ≤ capacity b)
    (htotal : ∀ r, (∑ b, quota b r) = demand r)
    (permutation : ∀ b, Equiv.Perm (Fin (capacity b)))
    (numbering : (Σ b : Bin, Fin (capacity b)) ↪ ℕ) :
    Function.Injective (assignedIndexEmbedding quota capacity demand hcapacity htotal permutation numbering) :=
  (assignedIndexEmbedding quota capacity demand hcapacity htotal permutation numbering).injective

def assignedSet {Bin Job : Type*} [Fintype Bin] [Fintype Job]
    (quota : Bin → Job → ℕ) (capacity : Bin → ℕ) (demand : Job → ℕ)
    (hcapacity : ∀ b, (∑ r, quota b r) ≤ capacity b)
    (htotal : ∀ r, (∑ b, quota b r) = demand r)
    (permutation : ∀ b, Equiv.Perm (Fin (capacity b)))
    (numbering : (Σ b : Bin, Fin (capacity b)) ↪ ℕ) (r : Job) : Finset ℕ :=
  Finset.univ.map ((Embedding.sigmaMk r).trans
    (assignedIndexEmbedding quota capacity demand hcapacity htotal permutation numbering))

theorem assignedSet_card {Bin Job : Type*} [Fintype Bin] [Fintype Job]
    (quota : Bin → Job → ℕ) (capacity : Bin → ℕ) (demand : Job → ℕ)
    (hcapacity : ∀ b, (∑ r, quota b r) ≤ capacity b)
    (htotal : ∀ r, (∑ b, quota b r) = demand r)
    (permutation : ∀ b, Equiv.Perm (Fin (capacity b)))
    (numbering : (Σ b : Bin, Fin (capacity b)) ↪ ℕ) (r : Job) :
    (assignedSet quota capacity demand hcapacity htotal permutation numbering r).card = demand r := by
  simp [assignedSet]

theorem assignedSet_disjoint {Bin Job : Type*} [Fintype Bin] [Fintype Job]
    (quota : Bin → Job → ℕ) (capacity : Bin → ℕ) (demand : Job → ℕ)
    (hcapacity : ∀ b, (∑ r, quota b r) ≤ capacity b)
    (htotal : ∀ r, (∑ b, quota b r) = demand r)
    (permutation : ∀ b, Equiv.Perm (Fin (capacity b)))
    (numbering : (Σ b : Bin, Fin (capacity b)) ↪ ℕ) {r s : Job} (hne : r ≠ s) :
    Disjoint (assignedSet quota capacity demand hcapacity htotal permutation numbering r)
      (assignedSet quota capacity demand hcapacity htotal permutation numbering s) := by
  apply Finset.disjoint_left.mpr
  intro n hn hs
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hn
  obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hs
  have heq : assignedIndexEmbedding quota capacity demand hcapacity htotal permutation numbering ⟨r, j⟩ =
      assignedIndexEmbedding quota capacity demand hcapacity htotal permutation numbering ⟨s, k⟩ := hj.trans hk.symm
  have he := (assigned_indices_distinct quota capacity demand hcapacity htotal permutation numbering) heq
  exact hne (congrArg Sigma.fst he)

theorem assignedIndex_mem_window {Bin Job : Type*} [Fintype Bin] [Fintype Job]
    (quota : Bin → Job → ℕ) (capacity : Bin → ℕ) (demand : Job → ℕ)
    (hcapacity : ∀ b, (∑ r, quota b r) ≤ capacity b)
    (htotal : ∀ r, (∑ b, quota b r) = demand r)
    (permutation : ∀ b, Equiv.Perm (Fin (capacity b)))
    (numbering : (Σ b : Bin, Fin (capacity b)) ↪ ℕ) (window : Job → Set ℕ)
    (hallowed : ∀ b r, 0 < quota b r → ∀ j : Fin (capacity b), numbering ⟨b, j⟩ ∈ window r)
    (r : Job) (j : Fin (demand r)) :
    assignedIndexEmbedding quota capacity demand hcapacity htotal permutation numbering ⟨r, j⟩ ∈ window r := by
  let copy := jobCopyEquiv quota demand htotal r j
  have hpositive : 0 < quota copy.1 r := Nat.zero_lt_of_lt copy.2.isLt
  exact hallowed copy.1 r hpositive _

theorem assignedSet_subset_window {Bin Job : Type*} [Fintype Bin] [Fintype Job]
    (quota : Bin → Job → ℕ) (capacity : Bin → ℕ) (demand : Job → ℕ)
    (hcapacity : ∀ b, (∑ r, quota b r) ≤ capacity b)
    (htotal : ∀ r, (∑ b, quota b r) = demand r)
    (permutation : ∀ b, Equiv.Perm (Fin (capacity b)))
    (numbering : (Σ b : Bin, Fin (capacity b)) ↪ ℕ) (window : Job → Set ℕ)
    (hallowed : ∀ b r, 0 < quota b r → ∀ j : Fin (capacity b), numbering ⟨b, j⟩ ∈ window r)
    (r : Job) :
    (↑(assignedSet quota capacity demand hcapacity htotal permutation numbering r) : Set ℕ) ⊆ window r := by
  intro n hn
  change n ∈ assignedSet quota capacity demand hcapacity htotal permutation numbering r at hn
  unfold assignedSet at hn
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hn
  rw [← hj]
  exact assignedIndex_mem_window quota capacity demand hcapacity htotal permutation numbering window hallowed r j

/-- Actual consecutive floor-length bins give the required global numbering
embedding. Any finite set of bins, including the empty set, can be used. -/
def binNumbering (m : ℕ) (hm : 1 ≤ m) (bins : Finset ℕ) :
    (Σ b : bins, Fin (Bins.binLength (Bins.binStart m b.1))) ↪ ℕ where
  toFun x := Bins.binStart m x.1.1 + x.2.1
  inj' := by
    rintro ⟨b₁, j₁⟩ ⟨b₂, j₂⟩ heq
    have hj₁ := j₁.isLt
    have hj₂ := j₂.isLt
    have hstart := Bins.binStart_strictMono m hm
    have hb : b₁.1 = b₂.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hstep := hstart.monotone (show b₁.1 + 1 ≤ b₂.1 by omega)
        rw [Bins.binStart] at hstep
        dsimp at heq
        omega
      · have hstep := hstart.monotone (show b₂.1 + 1 ≤ b₁.1 by omega)
        rw [Bins.binStart] at hstep
        dsimp at heq
        omega
    have hb' : b₁ = b₂ := Subtype.ext hb
    subst b₂
    have hj : j₁ = j₂ := Fin.ext (by dsimp at heq; omega)
    subst j₂
    rfl

def mainSlotEmbedding {Job : Type*} [Fintype Job] (quota : Job → ℕ)
    (capacity : ℕ) (hcapacity : (∑ r, quota r) ≤ capacity)
    (permutation : Equiv.Perm (Fin capacity)) :
    Fin (capacity - ∑ r, quota r) ↪ Fin capacity :=
  ⟨fun x => permutation ((BinAllocation.slotEquiv quota capacity hcapacity).symm (Sum.inr x)),
    permutation.injective.comp ((BinAllocation.slotEquiv quota capacity hcapacity).symm.injective.comp
      Sum.inr_injective)⟩

def mainSlots {Job : Type*} [Fintype Job] (quota : Job → ℕ)
    (capacity : ℕ) (hcapacity : (∑ r, quota r) ≤ capacity)
    (permutation : Equiv.Perm (Fin capacity)) : Finset (Fin capacity) :=
  Finset.univ.map (mainSlotEmbedding quota capacity hcapacity permutation)

theorem mainSlots_card {Job : Type*} [Fintype Job] (quota : Job → ℕ)
    (capacity : ℕ) (hcapacity : (∑ r, quota r) ≤ capacity)
    (permutation : Equiv.Perm (Fin capacity)) :
    (mainSlots quota capacity hcapacity permutation).card = capacity - ∑ r, quota r := by
  simp [mainSlots]

/-- The actual remaining main slots occupy at least one tenth of a valid
bin, independently of which permutation was drawn. -/
theorem mainSlots_density {Job : Type*} [Fintype Job] (quota : Job → ℕ)
    (capacity : ℕ) (hcapacity : (∑ r, quota r) ≤ capacity)
    (permutation : Equiv.Perm (Fin capacity))
    (hoccupancy : ((∑ r, quota r : ℕ) : ℝ) ≤ (9 / 10 : ℝ) * capacity) :
    (1 / 10 : ℝ) * capacity ≤ (mainSlots quota capacity hcapacity permutation).card := by
  rw [mainSlots_card, Nat.cast_sub hcapacity]
  linarith

theorem every_slot_assigned_or_main {Job : Type*} [Fintype Job] (quota : Job → ℕ)
    (capacity : ℕ) (hcapacity : (∑ r, quota r) ≤ capacity)
    (permutation : Equiv.Perm (Fin capacity)) (position : Fin capacity) :
    (∃ r : Job, ∃ j : Fin (quota r), permutedSlotEmbedding quota capacity hcapacity permutation ⟨r, j⟩ = position) ∨
      position ∈ mainSlots quota capacity hcapacity permutation := by
  let label := BinAllocation.slotEquiv quota capacity hcapacity (permutation.symm position)
  have hlabel : permutation ((BinAllocation.slotEquiv quota capacity hcapacity).symm label) = position := by
    simp [label]
  cases hcase : label with
  | inl job =>
      rw [hcase] at hlabel
      exact Or.inl ⟨job.1, job.2, hlabel⟩
  | inr main =>
      rw [hcase] at hlabel
      apply Or.inr
      exact Finset.mem_map.mpr ⟨main, Finset.mem_univ _, hlabel⟩

end

end TailPacking.WholeAllocation
