import Mathlib

/-!
# Admissible windows and principal-gap widths

Exact definitions and elementary analytic parts of Section 2. The asymptotic
window-length estimate (2.3) is not asserted in this module.
-/

namespace TailPacking.Windows

open Filter Set

noncomputable def windowFunction (a x : ℝ) : ℝ :=
  1 / (x + 1) + a * x ^ (-(5 / 4 : ℝ))

def admissible (H : ℝ) : Set ℕ :=
  {n | 1 ≤ n ∧ windowFunction 1 n ≤ H ∧ H ≤ windowFunction (11 / 10) n}

theorem admissible_iff_profile (H : ℝ) (n : ℕ) :
    n ∈ admissible H ↔ 1 ≤ n ∧
      (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤ H - 1 / ((n : ℝ) + 1) ∧
      H - 1 / ((n : ℝ) + 1) ≤ (11 / 10 : ℝ) * (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
  simp only [admissible, mem_setOf_eq, windowFunction, one_mul]
  constructor
  · rintro ⟨hn, ha, hb⟩
    exact ⟨hn, by linarith, by linarith⟩
  · rintro ⟨hn, ha, hb⟩
    exact ⟨hn, by linarith, by linarith⟩

theorem windowFunction_strictAntiOn {a : ℝ} (ha : 0 ≤ a) :
    StrictAntiOn (windowFunction a) (Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hr : 1 / (y + 1) < 1 / (x + 1) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hp := Real.rpow_le_rpow_of_nonpos hx0 hxy.le
    (show -(5 / 4 : ℝ) ≤ 0 by norm_num)
  exact add_lt_add_of_lt_of_le hr (mul_le_mul_of_nonneg_left hp ha)

theorem admissible_between {H : ℝ} {i j k : ℕ}
    (hi : i ∈ admissible H) (hk : k ∈ admissible H)
    (hij : i ≤ j) (hjk : j ≤ k) : j ∈ admissible H := by
  have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by have := hi.1; omega)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by have := hi.1; omega)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by have := hk.1; omega)
  refine ⟨by have := hi.1; omega, ?_, ?_⟩
  · exact ((windowFunction_strictAntiOn (a := 1) (by norm_num)).antitoneOn
      hi0 hj0 (by exact_mod_cast hij)).trans hi.2.1
  · exact hk.2.2.trans ((windowFunction_strictAntiOn (a := 11 / 10) (by norm_num)).antitoneOn
      hj0 hk0 (by exact_mod_cast hjk))

theorem windowFunction_tendsto_zero (a : ℝ) :
    Tendsto (fun n : ℕ => windowFunction a n) atTop (nhds 0) := by
  have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(5 / 4 : ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (show 0 < (5 / 4 : ℝ) by norm_num)).comp
      tendsto_natCast_atTop_atTop
  simpa [windowFunction] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add
      (tendsto_const_nhds.mul hp)

theorem admissible_finite {H : ℝ} (hH : 0 < H) : (admissible H).Finite := by
  have hsmall : ∀ᶠ n : ℕ in atTop, windowFunction (11 / 10) n < H :=
    (tendsto_order.1 (windowFunction_tendsto_zero (11 / 10))).2 H hH
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
  apply (Finset.finite_toSet (Finset.range N)).subset
  intro i hi
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra hn
  exact (not_lt_of_ge hi.2.2) (hN i (le_of_not_gt hn))

/-- The exact profile yields the natural width cap, before enlarging its
constant to 16 for the common endpoint/principal-job invariant. -/
theorem principal_width_cap {n : ℕ} (hn : 1 ≤ n) {g : ℝ}
    (hg : (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤ g) :
    1 / (n : ℝ) ≤ g ^ (4 / 5 : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hn0.le _) hg
    (show (0 : ℝ) ≤ 4 / 5 by norm_num)
  rw [← Real.rpow_mul hn0.le] at h
  norm_num at h
  simpa only [Real.rpow_neg_one, one_div] using h

theorem principal_gap_positive {n : ℕ} (hn : 1 ≤ n) {g : ℝ}
    (hg : (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤ g) : 0 < g := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact (Real.rpow_pos_of_pos hn0 _).trans_le hg

/-- This is the exact finite-sum envelope used before the integral estimate
in equation (6.2). It does not assume an asymptotic density of gap births. -/
theorem finite_gap_area_envelope (s : Finset ℕ) (g : ℕ → ℝ) (t : ℝ)
    (hupper : ∀ i ∈ s, g i ≤ (11 / 10 : ℝ) * (i : ℝ) ^ (-(5 / 4 : ℝ)))
    (hwait : ∀ i ∈ s, g i ≤ t) :
    (∑ i ∈ s, (1 / (i : ℝ)) * g i) ≤
      ∑ i ∈ s, (1 / (i : ℝ)) * min ((11 / 10 : ℝ) * (i : ℝ) ^ (-(5 / 4 : ℝ))) t := by
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (le_min (hupper i hi) (hwait i hi)) (by positivity)

end TailPacking.Windows
