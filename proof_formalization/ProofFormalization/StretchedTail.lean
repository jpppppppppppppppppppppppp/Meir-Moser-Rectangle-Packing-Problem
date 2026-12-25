import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Summable stretched-exponential budgets and vanishing natural-index tails. -/
namespace TailPacking.StretchedTail

open Filter
open scoped ENNReal

noncomputable section

theorem summable_exp_rpow {rate exponent : ℝ} (hrate : 0 < rate) (hexponent : 0 < exponent) :
    Summable (fun n : ℕ => Real.exp (-rate * (n : ℝ) ^ exponent)) := by
  have h := (isLittleO_exp_neg_mul_rpow_atTop hrate (-2 / exponent)).comp_tendsto
    ((tendsto_rpow_atTop hexponent).comp tendsto_natCast_atTop_atTop)
  have hp : (fun n : ℕ => ((n : ℝ) ^ exponent) ^ (-2 / exponent)) =
      (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
    funext n
    rw [← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    field_simp
  simp only [Function.comp_def] at h
  rw [hp] at h
  exact summable_of_isBigO_nat (Real.summable_nat_rpow.mpr (by norm_num)) h.isBigO

theorem summable_mul_exp_rpow (constant : ℝ) {rate exponent : ℝ}
    (hrate : 0 < rate) (hexponent : 0 < exponent) :
    Summable (fun n : ℕ => constant * Real.exp (-rate * (n : ℝ) ^ exponent)) :=
  (summable_exp_rpow hrate hexponent).mul_left constant

def budget (constant rate exponent : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (constant * Real.exp (-rate * (n : ℝ) ^ exponent))

theorem tsum_budget_ne_top {constant rate exponent : ℝ} (hconstant : 0 ≤ constant)
    (hrate : 0 < rate) (hexponent : 0 < exponent) :
    (∑' n, budget constant rate exponent n) ≠ ⊤ := by
  unfold budget
  exact (ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hconstant (Real.exp_pos _).le)
    (summable_mul_exp_rpow constant hrate hexponent)).symm ▸ ENNReal.ofReal_ne_top

theorem tendsto_budget_tail {constant rate exponent : ℝ} (hconstant : 0 ≤ constant)
    (hrate : 0 < rate) (hexponent : 0 < exponent) :
    Tendsto (fun start : ℕ => ∑' offset, budget constant rate exponent (offset + start)) atTop (nhds 0) :=
  ENNReal.tendsto_sum_nat_add _ (tsum_budget_ne_top hconstant hrate hexponent)

theorem budget_antitone {constant rate exponent : ℝ} (hconstant : 0 ≤ constant)
    (hrate : 0 ≤ rate) (hexponent : 0 ≤ exponent) : Antitone (budget constant rate exponent) := by
  intro first last horder
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hconstant
  apply Real.exp_le_exp.mpr
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg first)
    (show (first : ℝ) ≤ last by exact_mod_cast horder) hexponent
  exact mul_le_mul_of_nonpos_left hpow (neg_nonpos.mpr hrate)

end
end TailPacking.StretchedTail
