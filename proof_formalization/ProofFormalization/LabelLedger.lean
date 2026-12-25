import ProofFormalization.BinLabels

/-!
# Revealing a bin without changing previously revealed bins

Unrevealed positions are provisionally given the main label; a separate bin
certificate determines whether these provisional labels may be used physically.
Bad advance certificates leave the labels unchanged. Good bins replace their
own finite interval by the labels of the actual permutation.
-/

namespace TailPacking.LabelLedger

open Set Scheduling

noncomputable section

def indices (m bin : ℕ) : Finset ℕ := Finset.Ico (Bins.binStart m bin) (Bins.binStart m (bin + 1))

def mainIndices (label : ℕ → IndexLabel) (m bin : ℕ) : Finset ℕ :=
  (indices m bin).filter (fun i => label i = .main)

def Dense (label : ℕ → IndexLabel) (m : ℕ) : Prop :=
  ∀ bin : ℕ, (1 / 10 : ℝ) * Bins.binLength (Bins.binStart m bin) ≤ (mainIndices label m bin).card

def initial : ℕ → IndexLabel := fun _ => .main

theorem initial_dense (m : ℕ) : Dense initial m := by
  intro bin
  simp only [mainIndices, initial, Finset.filter_true, indices, Nat.card_Ico, Bins.binStart,
    Nat.add_sub_cancel_left]
  linarith [Nat.cast_nonneg (Bins.binLength (Bins.binStart m bin)) (α := ℝ)]

def reveal (old : ℕ → IndexLabel) (m bin : ℕ)
    (labels : Fin (Bins.binLength (Bins.binStart m bin)) → IndexLabel) (i : ℕ) : IndexLabel :=
  if h : Bins.binStart m bin ≤ i ∧ i < Bins.binStart m bin + Bins.binLength (Bins.binStart m bin) then
    labels ⟨i - Bins.binStart m bin, by omega⟩ else old i

theorem reveal_at_slot (old : ℕ → IndexLabel) (m bin : ℕ)
    (labels : Fin (Bins.binLength (Bins.binStart m bin)) → IndexLabel)
    (i : Fin (Bins.binLength (Bins.binStart m bin))) :
    reveal old m bin labels (Bins.binStart m bin + i) = labels i := by
  have hbound := i.isLt
  simp [reveal, hbound]

theorem reveal_outside (old : ℕ → IndexLabel) (m bin : ℕ)
    (labels : Fin (Bins.binLength (Bins.binStart m bin)) → IndexLabel) {i : ℕ}
    (hi : i ∉ indices m bin) : reveal old m bin labels i = old i := by
  have hnot : ¬ (Bins.binStart m bin ≤ i ∧ i < Bins.binStart m bin + Bins.binLength (Bins.binStart m bin)) := by
    simpa only [indices, Finset.mem_Ico, Bins.binStart] using hi
  simp only [reveal, dif_neg hnot]

theorem indices_disjoint (m : ℕ) (hm : 1 ≤ m) {first second : ℕ} (hne : first ≠ second) :
    Disjoint (indices m first) (indices m second) := by
  apply Finset.disjoint_left.mpr
  intro n hn hn'
  have hfirst := Finset.mem_Ico.mp hn
  have hsecond := Finset.mem_Ico.mp hn'
  have hmono := (Bins.binStart_strictMono m hm).monotone
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle := hmono (show first + 1 ≤ second by omega)
    omega
  · have hle := hmono (show second + 1 ≤ first by omega)
    omega

theorem reveal_preserves_other_bin (old : ℕ → IndexLabel) (m : ℕ) (hm : 1 ≤ m) (bin other : ℕ)
    (labels : Fin (Bins.binLength (Bins.binStart m bin)) → IndexLabel) (hne : other ≠ bin) :
    mainIndices (reveal old m bin labels) m other = mainIndices old m other := by
  ext i
  simp only [mainIndices, Finset.mem_filter]
  constructor
  · rintro ⟨hi, hlabel⟩
    have hout := Finset.disjoint_left.mp (indices_disjoint m hm hne) hi
    rw [reveal_outside old m bin labels (by exact hout)] at hlabel
    exact ⟨hi, hlabel⟩
  · rintro ⟨hi, hlabel⟩
    have hout := Finset.disjoint_left.mp (indices_disjoint m hm hne) hi
    exact ⟨hi, (reveal_outside old m bin labels hout).trans hlabel⟩

def slotNumbering (m bin : ℕ) : Fin (Bins.binLength (Bins.binStart m bin)) ↪ ℕ :=
  ⟨fun i => Bins.binStart m bin + i, fun i j h => Fin.ext (by dsimp at h; omega)⟩

theorem mainIndices_reveal_eq (old : ℕ → IndexLabel) (m bin : ℕ)
    (labels : Fin (Bins.binLength (Bins.binStart m bin)) → IndexLabel) :
    mainIndices (reveal old m bin labels) m bin =
      (Finset.univ.filter (fun i => labels i = .main)).map (slotNumbering m bin) := by
  ext i
  constructor
  · intro hi
    obtain ⟨hi, hlabel⟩ := Finset.mem_filter.mp hi
    have hinterval := Finset.mem_Ico.mp hi
    rw [Bins.binStart] at hinterval
    let j : Fin (Bins.binLength (Bins.binStart m bin)) := ⟨i - Bins.binStart m bin, by omega⟩
    have heq : Bins.binStart m bin + j = i := by dsimp [j]; omega
    refine Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, heq⟩
    rw [← heq, reveal_at_slot] at hlabel
    exact hlabel
  · intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · have hjlt := j.isLt
      change Bins.binStart m bin + j ∈ Finset.Ico _ _
      rw [Finset.mem_Ico, Bins.binStart]
      omega
    · exact (reveal_at_slot old m bin labels j).trans (Finset.mem_filter.mp hj).2

theorem reveal_dense {old : ℕ → IndexLabel} {m : ℕ} (hm : 1 ≤ m) (hdense : Dense old m) (bin : ℕ)
    (labels : Fin (Bins.binLength (Bins.binStart m bin)) → IndexLabel)
    (hnew : (1 / 10 : ℝ) * Bins.binLength (Bins.binStart m bin) ≤
      (Finset.univ.filter (fun i => labels i = .main)).card) : Dense (reveal old m bin labels) m := by
  intro other
  by_cases heq : other = bin
  · subst other
    rw [mainIndices_reveal_eq, Finset.card_map]
    exact hnew
  · rw [reveal_preserves_other_bin old m hm bin other labels heq]
    exact hdense other

theorem dense_main_set {label : ℕ → IndexLabel} {m : ℕ} (h : Dense label m) :
    MainRows.DenseMainPositions {i | label i = .main} m := by
  intro bin
  have heq : MainRows.mainCandidates {i | label i = .main} (Bins.binStart m bin)
      (Bins.binStart m (bin + 1)) = mainIndices label m bin := by
    ext i
    rw [MainRows.mem_mainCandidates]
    simp only [mainIndices, indices, Finset.mem_filter, Finset.mem_Ico, Set.mem_setOf_eq]
    tauto
  rw [heq]
  convert h bin using 1
  ring

def inheritedLabel : Option PackingState.PieceId → IndexLabel
  | none => .main
  | some key => .inherited key

theorem inheritedLabel_eq_main (owner : Option PackingState.PieceId) :
    inheritedLabel owner = .main ↔ owner = none := by
  cases owner <;> simp [inheritedLabel]

theorem actual_bin_labels_density {Job : Type*} [Fintype Job] (quota : Job → ℕ) (capacity : ℕ)
    (hcapacity : (∑ r, quota r) ≤ capacity) (permutation : Equiv.Perm (Fin capacity))
    (key : Job → PackingState.PieceId)
    (hoccupancy : (∑ r, (quota r : ℝ)) ≤ (9 / 10 : ℝ) * capacity) :
    (1 / 10 : ℝ) * capacity ≤ (Finset.univ.filter (fun position =>
      inheritedLabel ((BinLabels.owner quota capacity hcapacity permutation position).map key) = .main)).card := by
  have heq : Finset.univ.filter (fun position =>
      inheritedLabel ((BinLabels.owner quota capacity hcapacity permutation position).map key) = .main) =
      BinLabels.mainPositions quota capacity hcapacity permutation := by
    ext position
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, inheritedLabel_eq_main,
      Option.map_eq_none_iff, BinLabels.mainPositions]
  rw [heq]
  exact BinLabels.mainPositions_density quota capacity hcapacity permutation hoccupancy

end

end TailPacking.LabelLedger
