import Mathlib

/-!
# Exact area arithmetic

The telescoping identities in equations (7.1) and (13.2) of the manuscript.
Natural-number indices are restricted by `1 ≤ m`; Lean's value for division
by zero is never used to establish the positive-index theorem.
-/

namespace TailPacking

open scoped BigOperators
open Filter

noncomputable def tileArea (n : ℕ) : ℝ :=
  1 / ((n : ℝ) * ((n : ℝ) + 1))

theorem tileArea_nonneg (n : ℕ) : 0 ≤ tileArea n := by
  unfold tileArea
  positivity

theorem tileArea_pos {n : ℕ} (hn : 1 ≤ n) : 0 < tileArea n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold tileArea
  positivity

theorem tileArea_eq_sub {n : ℕ} (hn : 1 ≤ n) :
    tileArea n = 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hs : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold tileArea
  field_simp
  ring

theorem sum_tileArea (m k : ℕ) (hm : 1 ≤ m) :
    (∑ j ∈ Finset.range k, tileArea (m + j)) =
      1 / (m : ℝ) - 1 / ((m : ℝ) + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, tileArea_eq_sub (show 1 ≤ m + k by omega)]
    push_cast
    ring

theorem hasSum_tileArea_tail (m : ℕ) (hm : 1 ≤ m) :
    HasSum (fun j : ℕ => tileArea (m + j)) (1 / (m : ℝ)) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg
    (fun j => tileArea_nonneg (m + j)) _).2
  simp_rw [sum_tileArea m _ hm]
  have hz : Tendsto (fun k : ℕ => 1 / ((m : ℝ) + k)) atTop (nhds 0) := by
    simpa [Function.comp_def, Nat.cast_add, add_comm] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat m)
  simpa using tendsto_const_nhds.sub hz

theorem tsum_tileArea_tail (m : ℕ) (hm : 1 ≤ m) :
    (∑' j : ℕ, tileArea (m + j)) = 1 / (m : ℝ) :=
  (hasSum_tileArea_tail m hm).tsum_eq

theorem tsum_ofReal_tileArea_tail (m : ℕ) (hm : 1 ≤ m) :
    (∑' j : ℕ, ENNReal.ofReal (tileArea (m + j))) =
      ENNReal.ofReal (1 / (m : ℝ)) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => tileArea_nonneg (m + j))
    (hasSum_tileArea_tail m hm).summable, tsum_tileArea_tail m hm]

noncomputable def tailSide (m : ℕ) : ℝ := 1 / Real.sqrt (m : ℝ)

theorem tailSide_nonneg (m : ℕ) : 0 ≤ tailSide m := by
  unfold tailSide
  positivity

theorem tailSide_pos {m : ℕ} (hm : 1 ≤ m) : 0 < tailSide m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  unfold tailSide
  positivity

theorem tailSide_sq (m : ℕ) : tailSide m ^ 2 = 1 / (m : ℝ) := by
  unfold tailSide
  rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg m)]

theorem tailSide_eq_rpow_neg_half (m : ℕ) :
    tailSide m = (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [tailSide, Real.sqrt_eq_rpow, one_div, Real.rpow_neg (Nat.cast_nonneg m)]

end TailPacking
