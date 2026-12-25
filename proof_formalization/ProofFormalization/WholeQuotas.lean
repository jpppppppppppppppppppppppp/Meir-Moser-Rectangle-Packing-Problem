import ProofFormalization.WholeAllocation

/-!
# The shared-mark quotas of an entire finite bin family

Each job has one mark, used in every bin. Zero-length bins contribute zero,
and the natural-number quotas sum to the exact prescribed demand.
-/

namespace TailPacking.WholeQuotas

open Function

noncomputable section

def prefixLength (length : ℕ → ℕ) (j : ℕ) : ℕ := ∑ b ∈ Finset.range j, length b

theorem prefixLength_monotone (length : ℕ → ℕ) : Monotone (prefixLength length) := by
  intro i j hij
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hij)

theorem prefixLength_succ (length : ℕ → ℕ) (j : ℕ) :
    prefixLength length (j + 1) = prefixLength length j + length j :=
  Finset.sum_range_succ _ _

def quota (demand total : ℕ) (length : ℕ → ℕ) (mark : ℝ) (j : ℕ) : ℕ :=
  (Quotas.prefixQuota (Quotas.scaledPrefix demand total (fun j => (prefixLength length j : ℝ))) mark j).toNat

theorem quota_int_nonnegative (demand total : ℕ) (length : ℕ → ℕ) (mark : ℝ) (j : ℕ) :
    0 ≤ Quotas.prefixQuota (Quotas.scaledPrefix demand total (fun j => (prefixLength length j : ℝ))) mark j := by
  apply Quotas.prefixQuota_nonneg
  intro i j hij
  unfold Quotas.scaledPrefix
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg total)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg demand)
  dsimp only
  exact_mod_cast prefixLength_monotone length hij

theorem quota_cast (demand total : ℕ) (length : ℕ → ℕ) (mark : ℝ) (j : ℕ) :
    (quota demand total length mark j : ℤ) =
      Quotas.prefixQuota (Quotas.scaledPrefix demand total (fun j => (prefixLength length j : ℝ))) mark j :=
  Int.toNat_of_nonneg (quota_int_nonnegative demand total length mark j)

theorem quota_zero_length (demand total : ℕ) (length : ℕ → ℕ) (mark : ℝ) (j : ℕ)
    (hlength : length j = 0) : quota demand total length mark j = 0 := by
  unfold quota Quotas.prefixQuota Quotas.scaledPrefix
  dsimp only
  rw [prefixLength_succ, hlength, add_zero]
  simp

theorem sum_quotas_exact (demand count : ℕ) (length : ℕ → ℕ) (mark : ℝ)
    (htotal : 0 < prefixLength length count) (hmark : mark ∈ Set.Ico (0 : ℝ) 1) :
    (∑ b ∈ Finset.range count, quota demand (prefixLength length count) length mark b) = demand := by
  have h := Quotas.scaledPrefix_exact_total (demand := demand)
    (cumulative := fun j => (prefixLength length j : ℝ)) (count := count)
    (total := (prefixLength length count : ℝ))
    (by exact_mod_cast htotal) (by simp [prefixLength]) rfl hmark.1 hmark.2
  have hcast : ((∑ b ∈ Finset.range count,
      quota demand (prefixLength length count) length mark b : ℕ) : ℤ) = demand := by
    push_cast
    simp_rw [quota_cast]
    exact h
  exact_mod_cast hcast

theorem sum_quotas_fin_exact (demand count : ℕ) (length : ℕ → ℕ) (mark : ℝ)
    (htotal : 0 < prefixLength length count) (hmark : mark ∈ Set.Ico (0 : ℝ) 1) :
    (∑ b : Fin count, quota demand (prefixLength length count) length mark b.1) = demand := by
  rw [Fin.sum_univ_eq_sum_range]
  exact sum_quotas_exact demand count length mark htotal hmark

theorem quota_positive_implies_length_positive (demand total : ℕ) (length : ℕ → ℕ)
    (mark : ℝ) (j : ℕ) (hquota : 0 < quota demand total length mark j) : 0 < length j := by
  by_contra hzero
  have hz : length j = 0 := by omega
  rw [quota_zero_length demand total length mark j hz] at hquota
  omega

/-- The finite assignment theorem with the paper's actual shared-mark
rounding, rather than an assumed equation for the total quota. -/
theorem exists_exact_disjoint_assignment {Job : Type*} [Fintype Job]
    (count : ℕ) (demand : Job → ℕ) (length : Job → ℕ → ℕ) (mark : Job → ℝ)
    (capacity : Fin count → ℕ)
    (htotal : ∀ r, 0 < prefixLength (length r) count)
    (hmark : ∀ r, mark r ∈ Set.Ico (0 : ℝ) 1)
    (hcapacity : ∀ b : Fin count,
      (∑ r, quota (demand r) (prefixLength (length r) count) (length r) (mark r) b.1) ≤ capacity b)
    (permutation : ∀ b, Equiv.Perm (Fin (capacity b)))
    (numbering : (Σ b : Fin count, Fin (capacity b)) ↪ ℕ)
    (window : Job → Set ℕ)
    (hallowed : ∀ b : Fin count, ∀ r, 0 < length r b.1 →
      ∀ j : Fin (capacity b), numbering ⟨b, j⟩ ∈ window r) :
    ∃ assigned : Job → Finset ℕ,
      (∀ r, (assigned r).card = demand r) ∧
      (∀ r, (↑(assigned r) : Set ℕ) ⊆ window r) ∧
      ∀ r s, r ≠ s → Disjoint (assigned r) (assigned s) := by
  let quotas := fun (b : Fin count) (r : Job) =>
    quota (demand r) (prefixLength (length r) count) (length r) (mark r) b.1
  have hsum : ∀ r, (∑ b, quotas b r) = demand r := fun r =>
    sum_quotas_fin_exact (demand r) count (length r) (mark r) (htotal r) (hmark r)
  have hwindow : ∀ b r, 0 < quotas b r → ∀ j : Fin (capacity b), numbering ⟨b, j⟩ ∈ window r := by
    intro b r hq j
    exact hallowed b r (quota_positive_implies_length_positive _ _ _ _ _ hq) j
  refine ⟨WholeAllocation.assignedSet quotas capacity demand hcapacity hsum permutation numbering, ?_, ?_, ?_⟩
  · exact WholeAllocation.assignedSet_card quotas capacity demand hcapacity hsum permutation numbering
  · exact WholeAllocation.assignedSet_subset_window quotas capacity demand hcapacity hsum permutation numbering window hwindow
  · intro r s hrs
    exact WholeAllocation.assignedSet_disjoint quotas capacity demand hcapacity hsum permutation numbering hrs

end

end TailPacking.WholeQuotas
