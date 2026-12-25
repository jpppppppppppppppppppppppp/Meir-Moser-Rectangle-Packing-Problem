import ProofFormalization.Windows
import ProofFormalization.Reservoir

/-!
# The uniform deterministic principal-gap area estimate

This module follows the decreasing-function integral comparison of Section 6.
Finite sets of source indices express the no-repeated-source-index condition.
-/

namespace TailPacking.DustArea

open Set MeasureTheory

theorem sum_Icc_le_first_add_integral {f : ℝ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hf : AntitoneOn f (Icc (a : ℝ) b)) :
    (∑ i ∈ Finset.Icc a b, f i) ≤ f a + ∫ x in (a : ℝ)..b, f x := by
  have h := hf.sum_le_integral_Ico hab
  have hshift : (∑ i ∈ Finset.Ico a b, f (i + 1 : ℕ)) =
      ∑ i ∈ Finset.Ico (a + 1) (b + 1), f i := by
    simpa [add_comm] using (Finset.sum_Ico_add (fun i : ℕ => f i) a b 1)
  rw [hshift] at h
  rw [← Finset.Ico_add_one_right_eq_Icc]
  have hdecomp := Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hab)
    (fun i : ℕ => f i)
  change (∑ i ∈ Finset.Ico a (b + 1), f i) = _ at hdecomp
  rw [hdecomp]
  linarith

theorem finite_sum_le_interval {f : ℝ → ℝ} (s : Finset ℕ) {a b : ℕ}
    (hindices : ∀ i ∈ s, a ≤ i ∧ i ≤ b)
    (hf : ∀ x ∈ Icc (a : ℝ) b, 0 ≤ f x) :
    (∑ i ∈ s, f i) ≤ ∑ i ∈ Finset.Icc a b, f i := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact Finset.mem_Icc.mpr (hindices i hi)
  · intro i hi _
    have hi' := Finset.mem_Icc.mp hi
    exact hf i ⟨by exact_mod_cast hi'.1, by exact_mod_cast hi'.2⟩

theorem harmonic_sum_interval_bound {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∑ i ∈ Finset.Icc a b, 1 / (i : ℝ)) ≤
      1 / (a : ℝ) + Real.log ((b : ℝ) / a) := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hanti : AntitoneOn (fun x : ℝ => 1 / x) (Icc (a : ℝ) b) := by
    intro x hx y hy hxy
    exact one_div_le_one_div_of_le (ha0.trans_le hx.1) hxy
  simpa only [integral_one_div_of_pos ha0 hb0] using sum_Icc_le_first_add_integral hab hanti

theorem power_sum_interval_bound {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    {p : ℝ} (hp : 0 < p) :
    (∑ i ∈ Finset.Icc a b, (i : ℝ) ^ (-p - 1)) ≤
      (a : ℝ) ^ (-p - 1) + (a : ℝ) ^ (-p) / p := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-p - 1)) (Icc (a : ℝ) b) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (ha0.trans_le hx.1) hxy (by linarith)
  have h := sum_Icc_le_first_add_integral hab hanti
  have hzero : (0 : ℝ) ∉ uIcc (a : ℝ) b := notMem_uIcc_of_lt ha0 hb0
  rw [integral_rpow (Or.inr ⟨by linarith, hzero⟩)] at h
  have he : -p - 1 + 1 = -p := by ring
  rw [he] at h
  have htail : ((b : ℝ) ^ (-p) - (a : ℝ) ^ (-p)) / (-p) ≤
      (a : ℝ) ^ (-p) / p := by
    rw [div_neg]
    have hpow := Real.rpow_nonneg hb0.le (-p)
    apply (le_div_iff₀ hp).mpr
    field_simp
    linarith
  linarith

theorem finite_harmonic_sum_bound (s : Finset ℕ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (hindices : ∀ i ∈ s, a ≤ (i : ℝ) ∧ (i : ℝ) ≤ b) :
    (∑ i ∈ s, 1 / (i : ℝ)) ≤ 1 / a + Real.log (b / a) := by
  have hlog : 0 ≤ Real.log (b / a) :=
    Real.log_nonneg ((one_le_div ha).2 hab)
  obtain hempty | hnonempty := s.eq_empty_or_nonempty
  · subst s
    simp only [Finset.sum_empty]
    positivity
  let lo := s.min' hnonempty
  let hi := s.max' hnonempty
  have hlo_mem : lo ∈ s := s.min'_mem hnonempty
  have hhi_mem : hi ∈ s := s.max'_mem hnonempty
  have hlo : a ≤ (lo : ℝ) := (hindices lo hlo_mem).1
  have hhi : (hi : ℝ) ≤ b := (hindices hi hhi_mem).2
  have hlo0 : 1 ≤ lo := by
    have hh : (0 : ℝ) < lo := ha.trans_le hlo
    have : 0 < lo := by exact_mod_cast hh
    omega
  have hlohi : lo ≤ hi := s.min'_le_max' hnonempty
  have hsubset : ∀ i ∈ s, lo ≤ i ∧ i ≤ hi :=
    fun i hi => ⟨s.min'_le i hi, s.le_max' i hi⟩
  have hsum := finite_sum_le_interval s hsubset
    (f := fun x : ℝ => 1 / x)
    (by intro x hx; exact one_div_nonneg.mpr ((Nat.cast_nonneg lo).trans hx.1))
  have hbound := harmonic_sum_interval_bound hlo0 hlohi
  have hinv := one_div_le_one_div_of_le ha hlo
  have hratio : (hi : ℝ) / lo ≤ b / a := by
    exact div_le_div₀ (ha.le.trans hab) hhi ha hlo
  have hlog' : Real.log ((hi : ℝ) / lo) ≤ Real.log (b / a) := by
    apply Real.log_le_log
    · have hh : (0 : ℝ) < hi := by exact_mod_cast (show 0 < hi by omega)
      exact div_pos hh (ha.trans_le hlo)
    · exact hratio
  linarith

theorem finite_power_sum_bound (s : Finset ℕ) {a p : ℝ}
    (ha : 0 < a) (hp : 0 < p) (hindices : ∀ i ∈ s, a ≤ (i : ℝ)) :
    (∑ i ∈ s, (i : ℝ) ^ (-p - 1)) ≤ a ^ (-p - 1) + a ^ (-p) / p := by
  obtain hempty | hnonempty := s.eq_empty_or_nonempty
  · subst s
    simp only [Finset.sum_empty]
    positivity
  let lo := s.min' hnonempty
  let hi := s.max' hnonempty
  have hlo : a ≤ (lo : ℝ) := hindices lo (s.min'_mem hnonempty)
  have hlo0 : 1 ≤ lo := by
    have hh : (0 : ℝ) < lo := ha.trans_le hlo
    have : 0 < lo := by exact_mod_cast hh
    omega
  have hlohi : lo ≤ hi := s.min'_le_max' hnonempty
  have hsubset : ∀ i ∈ s, lo ≤ i ∧ i ≤ hi :=
    fun i hi => ⟨s.min'_le i hi, s.le_max' i hi⟩
  have hsum := finite_sum_le_interval s hsubset
    (f := fun x : ℝ => x ^ (-p - 1))
    (by intro x hx; exact Real.rpow_nonneg ((Nat.cast_nonneg lo).trans hx.1) _)
  have hbound := power_sum_interval_bound hlo0 hlohi hp
  have hfirst := Real.rpow_le_rpow_of_nonpos ha hlo (show -p - 1 ≤ 0 by linarith)
  have htail := div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos ha hlo (show -p ≤ 0 by linarith)) hp.le
  linarith

theorem finite_gap_integral_envelope (s : Finset ℕ) (gap : ℕ → ℝ)
    {a b p B t : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : 0 < p)
    (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hindices : ∀ i ∈ s, a ≤ (i : ℝ))
    (hgap : ∀ i ∈ s, gap i ≤ t ∧ gap i ≤ B * (i : ℝ) ^ (-p)) :
    (∑ i ∈ s, (1 / (i : ℝ)) * gap i) ≤
      t * (1 / a + Real.log (b / a)) +
        B * (b ^ (-p - 1) + b ^ (-p) / p) := by
  classical
  let low : Finset ℕ := s.filter (fun i : ℕ => (i : ℝ) ≤ b)
  let high : Finset ℕ := s.filter (fun i : ℕ => ¬(i : ℝ) ≤ b)
  have hlow : (∑ i ∈ low, (1 / (i : ℝ)) * gap i) ≤
      t * (1 / a + Real.log (b / a)) := by
    have hsum : (∑ i ∈ low, (1 / (i : ℝ)) * gap i) ≤
        t * (∑ i ∈ low, 1 / (i : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hmem := (Finset.mem_filter.mp hi).1
      have h := mul_le_mul_of_nonneg_left (hgap i hmem).1
        (one_div_nonneg.mpr (Nat.cast_nonneg i))
      simpa [mul_comm] using h
    have hi : ∀ i ∈ low, a ≤ (i : ℝ) ∧ (i : ℝ) ≤ b := by
      intro i hi
      have hm := Finset.mem_filter.mp hi
      exact ⟨hindices i hm.1, hm.2⟩
    exact hsum.trans (mul_le_mul_of_nonneg_left (finite_harmonic_sum_bound low ha hab hi) ht)
  have hhigh : (∑ i ∈ high, (1 / (i : ℝ)) * gap i) ≤
      B * (b ^ (-p - 1) + b ^ (-p) / p) := by
    have hsum : (∑ i ∈ high, (1 / (i : ℝ)) * gap i) ≤
        B * (∑ i ∈ high, (i : ℝ) ^ (-p - 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hmem := (Finset.mem_filter.mp hi).1
      have hi0 : (0 : ℝ) < i := ha.trans_le (hindices i hmem)
      calc
        _ ≤ (1 / (i : ℝ)) * (B * (i : ℝ) ^ (-p)) :=
          mul_le_mul_of_nonneg_left (hgap i hmem).2 (by positivity)
        _ = B * (i : ℝ) ^ (-p - 1) := by
          rw [sub_eq_add_neg, Real.rpow_add hi0, Real.rpow_neg_one]
          ring
    have hi : ∀ i ∈ high, b ≤ (i : ℝ) := by
      intro i hi
      exact (lt_of_not_ge (Finset.mem_filter.mp hi).2).le
    exact hsum.trans (mul_le_mul_of_nonneg_left
      (finite_power_sum_bound high (ha.trans_le hab) hp hi) hB)
  have hsplit := Finset.sum_filter_add_sum_filter_not s
    (fun i : ℕ => (i : ℝ) ≤ b) (fun i : ℕ => (1 / (i : ℝ)) * gap i)
  change (∑ i ∈ low, (1 / (i : ℝ)) * gap i) +
    (∑ i ∈ high, (1 / (i : ℝ)) * gap i) = _ at hsplit
  linarith

/-- Exact uniform bound, with the paper's leading constant and an explicit
rounding error. It holds for every positive cutoff and every finite family,
without any independence or birth-density hypothesis. -/
theorem principal_gap_area_bound (s : Finset ℕ) (gap : ℕ → ℝ) {t : ℝ}
    (ht : 0 < t) (hindices : ∀ i ∈ s, 1 ≤ i)
    (hprofile : ∀ i ∈ s,
      (i : ℝ) ^ (-(5 / 4 : ℝ)) ≤ gap i ∧
      gap i ≤ (11 / 10 : ℝ) * (i : ℝ) ^ (-(5 / 4 : ℝ)))
    (hwaiting : ∀ i ∈ s, gap i ≤ t) :
    (∑ i ∈ s, (1 / (i : ℝ)) * gap i) ≤
      Reservoir.dustCoefficient * t + 2 * t ^ (9 / 5 : ℝ) := by
  let a : ℝ := t ^ (-(4 / 5 : ℝ))
  let b : ℝ := (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * a
  have ha : 0 < a := Real.rpow_pos_of_pos ht _
  have hB : (0 : ℝ) < 11 / 10 := by norm_num
  have hBpow : 1 ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) :=
    Real.one_le_rpow (by norm_num) (by norm_num)
  have hab : a ≤ b := by dsimp [b]; nlinarith
  have hb : 0 < b := ha.trans_le hab
  have hind : ∀ i ∈ s, a ≤ (i : ℝ) := by
    intro i hi
    have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by have := hindices i hi; omega)
    have hpower := Real.rpow_le_rpow_of_nonpos
      (Real.rpow_pos_of_pos hi0 (-(5 / 4 : ℝ)))
      ((hprofile i hi).1.trans (hwaiting i hi))
      (show -(4 / 5 : ℝ) ≤ 0 by norm_num)
    rw [← Real.rpow_mul hi0.le] at hpower
    norm_num at hpower
    exact hpower
  have hbound := finite_gap_integral_envelope s gap ha hab
    (show (0 : ℝ) < 5 / 4 by norm_num) hB.le ht.le hind
    (fun i hi => ⟨hwaiting i hi, (hprofile i hi).2⟩)
  have hlog : Real.log (b / a) = (4 / 5 : ℝ) * Real.log (11 / 10 : ℝ) := by
    dsimp [b]
    rw [mul_div_cancel_right₀ _ ha.ne', Real.log_rpow hB]
  have hapow : a ^ (-(5 / 4 : ℝ)) = t := by
    dsimp [a]
    rw [← Real.rpow_mul ht.le]
    norm_num
  have hbpow : (11 / 10 : ℝ) * b ^ (-(5 / 4 : ℝ)) = t := by
    dsimp [b]
    rw [Real.mul_rpow (Real.rpow_nonneg hB.le _) ha.le,
      ← Real.rpow_mul hB.le, hapow]
    norm_num
    ring
  have hbnext : (11 / 10 : ℝ) * b ^ (-(5 / 4 : ℝ) - 1) = t / b := by
    rw [sub_eq_add_neg, Real.rpow_add hb, Real.rpow_neg_one]
    rw [← mul_assoc, hbpow, div_eq_mul_inv]
  have herror : t / b ≤ t / a := div_le_div_of_nonneg_left ht.le ha hab
  have hta : t / a = t ^ (9 / 5 : ℝ) := by
    have hh := Real.rpow_sub ht (1 : ℝ) (-(4 / 5 : ℝ))
    norm_num at hh
    exact hh.symm
  rw [hlog] at hbound
  simp only [mul_add] at hbound
  have hbterm : (11 / 10 : ℝ) * (b ^ (-(5 / 4 : ℝ)) / (5 / 4 : ℝ)) =
      t / (5 / 4 : ℝ) := by rw [← mul_div_assoc, hbpow]
  rw [hbnext, hbterm] at hbound
  simp only [mul_one_div] at hbound
  unfold Reservoir.dustCoefficient
  nlinarith

/-- The infinite-family form of Lemma 6.1, including actual summability.
Membership in `sources` selects arbitrary waiting gaps; there is at most one
gap for each natural-number source index by the function representation. -/
theorem principal_gap_area_summable_and_tsum_bound (sources : Set ℕ)
    (gap : ℕ → ℝ) {t : ℝ} (ht : 0 < t)
    (hindices : ∀ i ∈ sources, 1 ≤ i)
    (hprofile : ∀ i ∈ sources,
      (i : ℝ) ^ (-(5 / 4 : ℝ)) ≤ gap i ∧
      gap i ≤ (11 / 10 : ℝ) * (i : ℝ) ^ (-(5 / 4 : ℝ)))
    (hwaiting : ∀ i ∈ sources, gap i ≤ t) :
    Summable (fun i : ℕ => sources.indicator (fun j => (1 / (j : ℝ)) * gap j) i) ∧
      (∑' i : ℕ, sources.indicator (fun j => (1 / (j : ℝ)) * gap j) i) ≤
        Reservoir.dustCoefficient * t + 2 * t ^ (9 / 5 : ℝ) := by
  classical
  let f : ℕ → ℝ := sources.indicator (fun i => (1 / (i : ℝ)) * gap i)
  have hf : 0 ≤ f := by
    intro i
    by_cases hi : i ∈ sources
    · simp only [f, Set.indicator_of_mem hi]
      apply mul_nonneg (by positivity)
      exact (Real.rpow_nonneg (Nat.cast_nonneg i) _).trans (hprofile i hi).1
    · simp [f, hi]
  have hsum (s : Finset ℕ) : (∑ i ∈ s, f i) ≤
      Reservoir.dustCoefficient * t + 2 * t ^ (9 / 5 : ℝ) := by
    have h := principal_gap_area_bound (s.filter (fun i => i ∈ sources)) gap ht
      (fun i hi => hindices i (Finset.mem_filter.mp hi).2)
      (fun i hi => hprofile i (Finset.mem_filter.mp hi).2)
      (fun i hi => hwaiting i (Finset.mem_filter.mp hi).2)
    simpa only [Finset.sum_filter, f, Set.indicator] using h
  exact ⟨summable_of_sum_le hf hsum, Real.tsum_le_of_sum_le hf hsum⟩

/-- A quantified uniform version of the little-error assertion: the same
cutoff works for every finite history and every allowable choice of heights. -/
theorem principal_gap_uniform_area_estimate {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ t : ℝ, 0 < t → t ≤ delta →
      ∀ s : Finset ℕ, ∀ gap : ℕ → ℝ,
        (∀ i ∈ s, 1 ≤ i) →
        (∀ i ∈ s, (i : ℝ) ^ (-(5 / 4 : ℝ)) ≤ gap i ∧
          gap i ≤ (11 / 10 : ℝ) * (i : ℝ) ^ (-(5 / 4 : ℝ))) →
        (∀ i ∈ s, gap i ≤ t) →
        (∑ i ∈ s, (1 / (i : ℝ)) * gap i) ≤
          (Reservoir.dustCoefficient + epsilon) * t := by
  let delta : ℝ := (epsilon / 2) ^ (5 / 4 : ℝ)
  have he : 0 < epsilon / 2 := by positivity
  refine ⟨delta, Real.rpow_pos_of_pos he _, ?_⟩
  intro t ht htd s gap hindices hprofile hwaiting
  have hbound := principal_gap_area_bound s gap ht hindices hprofile hwaiting
  have hpower : t ^ (4 / 5 : ℝ) ≤ epsilon / 2 := by
    have h := Real.rpow_le_rpow ht.le htd (show (0 : ℝ) ≤ 4 / 5 by norm_num)
    dsimp [delta] at h
    rw [← Real.rpow_mul he.le] at h
    norm_num at h
    exact h
  have hidentity : t ^ (9 / 5 : ℝ) = t * t ^ (4 / 5 : ℝ) := by
    have h := Real.rpow_add ht (1 : ℝ) (4 / 5 : ℝ)
    norm_num at h
    exact h
  rw [hidentity] at hbound
  nlinarith

end TailPacking.DustArea
