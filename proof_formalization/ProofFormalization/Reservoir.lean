import Mathlib
import ProofFormalization.Area

/-!
# Primary-rectangle geometry and exact area-ledger implications

This module checks the deterministic implications in Sections 5.2 and 7 of
`research/large_tail_paper.tex`.  It does not construct the four regions of the
ledger or prove the random history satisfies the input area bounds.
-/

namespace TailPacking.Reservoir

noncomputable section

def dustCoefficient : ℝ := (1 + Real.log (11 / 10)) / (5 / 4)

def endpointBudget : ℝ := 1 / 10000

/-- A rational logarithm bound: `(253 / 250)^8 > 11 / 10`, while
`8 * log (253 / 250) ≤ 8 * (253 / 250 - 1) = 12 / 125`.
No decimal approximation or numerical evaluation of the logarithm is used. -/
theorem log_eleven_tenths_upper : Real.log (11 / 10) < (12 / 125 : ℝ) := by
  have hpower : (11 / 10 : ℝ) < (253 / 250 : ℝ) ^ 8 := by norm_num
  have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 11 / 10) hpower
  rw [Real.log_pow] at hlog
  have hbase := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 253 / 250)
  norm_num at hlog hbase
  linarith

theorem dust_coefficient_bounds :
    0 < dustCoefficient ∧ dustCoefficient < (877 / 1000 : ℝ) ∧
      0 < 1 - dustCoefficient - endpointBudget := by
  have hlogLower : 0 ≤ Real.log (11 / 10 : ℝ) := Real.log_nonneg (by norm_num)
  have hlogUpper := log_eleven_tenths_upper
  dsimp [dustCoefficient, endpointBudget]
  constructor
  · linarith
  constructor <;> linarith

/-- If the old longer side remains longer after the cut, the new dimensions
are `w` and `h - stripHeight`. -/
theorem aspect_ratio_without_swap {w h stripHeight : ℝ}
    (hw : 0 < w) (hupper : h ≤ 2 * w) (hstrip : 0 ≤ stripHeight)
    (hremain : w ≤ h - stripHeight) :
    0 < w ∧ w ≤ h - stripHeight ∧ h - stripHeight ≤ 2 * w := by
  exact ⟨hw, hremain, by linarith⟩

/-- If the old longer side becomes the shorter side, exchange their local
names. Equality `h - stripHeight = w` is allowed here as well. -/
theorem aspect_ratio_with_swap {w h stripHeight : ℝ}
    (hw : 0 < w) (horder : w ≤ h) (hstrip : stripHeight ≤ w / 2)
    (hremain : h - stripHeight ≤ w) :
    0 < h - stripHeight ∧ h - stripHeight ≤ w ∧ w ≤ 2 * (h - stripHeight) := by
  constructor
  · linarith
  exact ⟨hremain, by linarith⟩

/-- Lemma 5.2 with the post-cut orientation represented by `min` and `max`.
Positive old width and nonnegative strip height make explicit the geometric
domain of the paper's statement. The strip fits and leaves positive area. -/
theorem strip_preserves_aspect_ratio {w h stripHeight : ℝ}
    (hw : 0 < w) (horder : w ≤ h) (hupper : h ≤ 2 * w)
    (hstripNonneg : 0 ≤ stripHeight) (hstripSmall : stripHeight ≤ w / 2) :
    0 < min w (h - stripHeight) ∧
      max w (h - stripHeight) ≤ 2 * min w (h - stripHeight) := by
  by_cases hremain : w ≤ h - stripHeight
  · rw [min_eq_left hremain, max_eq_right hremain]
    exact ⟨hw, by linarith⟩
  · have hremain' : h - stripHeight ≤ w := le_of_not_ge hremain
    rw [min_eq_right hremain', max_eq_left hremain']
    obtain ⟨hpositive, horder', hratio⟩ :=
      aspect_ratio_with_swap hw horder hstripSmall hremain'
    exact ⟨hpositive, hratio⟩

/-- Exact area lost to a full strip, independent of orientation. -/
theorem strip_area_identity (w h stripHeight : ℝ) :
    w * h = w * stripHeight + w * (h - stripHeight) := by
  ring

/-- Positive shorter and longer sides of aspect ratio at most two satisfy the
square-root estimates used in the bootstrap. -/
theorem shorter_side_bounds_of_area {w h : ℝ}
    (hw : 0 ≤ w) (horder : w ≤ h) (hupper : h ≤ 2 * w) :
    Real.sqrt (w * h / 2) ≤ w ∧ w ≤ Real.sqrt (w * h) := by
  have hh : 0 ≤ h := hw.trans horder
  have harea : 0 ≤ w * h := mul_nonneg hw hh
  constructor
  · apply (Real.sqrt_le_iff).2
    constructor
    · exact hw
    · have hmul := mul_le_mul_of_nonneg_left hupper hw
      nlinarith
  · apply (Real.le_sqrt hw harea).2
    simpa only [pow_two] using mul_le_mul_of_nonneg_left horder hw

/-- Inserting explicit lower and upper area estimates gives the shorter-side
bounds used to show that the next sufficiently small strip fits. -/
theorem primary_shorter_side_bounds {w h alpha N : ℝ}
    (hw : 0 ≤ w) (horder : w ≤ h) (hupper : h ≤ 2 * w)
    (hareaLower : alpha / N ≤ w * h) (hareaUpper : w * h ≤ 1 / N) :
    Real.sqrt (alpha / N / 2) ≤ w ∧ w ≤ Real.sqrt (1 / N) := by
  obtain ⟨hlower, hupper'⟩ := shorter_side_bounds_of_area hw horder hupper
  constructor
  · exact (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hareaLower (by norm_num))).trans hlower
  · exact hupper'.trans (Real.sqrt_le_sqrt hareaUpper)

/-- Every tile of index at least `N ≥ 1` has area at most `1 / N²`. -/
theorem tile_area_le_inv_square {N i : ℕ} (hN : 1 ≤ N) (hi : N ≤ i) :
    tileArea i ≤ 1 / (N : ℝ) ^ 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hiN : (N : ℝ) ≤ i := by exact_mod_cast hi
  have hipos : (0 : ℝ) < i := lt_of_lt_of_le hNpos hiN
  unfold tileArea
  apply (div_le_div_iff₀ (mul_pos hipos (by linarith)) (sq_pos_of_pos hNpos)).2
  nlinarith

/-- The finite reserved-area estimate once the admissible range of indices
has been established by the scheduling argument. A `Finset` expresses that
no tile index is counted twice. -/
theorem reserved_area_cardinality_bound (s : Finset ℕ) {N : ℕ} (hN : 1 ≤ N)
    (hindices : ∀ i ∈ s, N ≤ i) :
    (∑ i ∈ s, tileArea i) ≤ (s.card : ℝ) / (N : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ _ ∈ s, (1 / (N : ℝ) ^ 2) :=
      Finset.sum_le_sum (fun i hi => tile_area_le_inv_square hN (hindices i hi))
    _ = _ := by simp [div_eq_mul_inv]

/-- Explicit inclusive-range version of the reserved-area bound. The `+ 1`
accounts for both endpoints and remains present when the range has length 0. -/
theorem reserved_area_interval_bound (s : Finset ℕ) {N span : ℕ} (hN : 1 ≤ N)
    (hindices : ∀ i ∈ s, N ≤ i ∧ i ≤ N + span) :
    (∑ i ∈ s, tileArea i) ≤ ((span : ℝ) + 1) / (N : ℝ) ^ 2 := by
  have hsubset : s ⊆ Finset.Icc N (N + span) := by
    intro i hi
    exact Finset.mem_Icc.mpr (hindices i hi)
  have hcard : s.card ≤ span + 1 := by
    have hcard' := Finset.card_le_card hsubset
    simp only [Nat.card_Icc] at hcard'
    omega
  have hcardReal : (s.card : ℝ) ≤ (span : ℝ) + 1 := by exact_mod_cast hcard
  exact (reserved_area_cardinality_bound s hN (fun i hi => (hindices i hi).1)).trans
    (div_le_div_of_nonneg_right hcardReal (sq_nonneg _))

/-- The four-component ledger gives an exact lower bound once upper bounds
for the three non-primary components have been supplied. The error variables
are explicit; no asymptotic notation is treated as an assumption-free fact. -/
theorem primary_area_lower_bound {N primary principal endpoint reserved
    d endpointAllowance principalError endpointError reservedError : ℝ}
    (hN : 0 < N)
    (hledger : primary + principal + endpoint + reserved = 1 / N)
    (hprincipal : principal ≤ (d + principalError) / N)
    (hendpoint : endpoint ≤ (endpointAllowance + endpointError) / N)
    (hreserved : reserved ≤ reservedError / N) :
    (1 - d - endpointAllowance - principalError - endpointError - reservedError) / N
      ≤ primary := by
  apply (div_le_iff₀ hN).2
  have hprincipal' := (le_div_iff₀ hN).1 hprincipal
  have hendpoint' := (le_div_iff₀ hN).1 hendpoint
  have hreserved' := (le_div_iff₀ hN).1 hreserved
  have hledger' := congrArg (fun x : ℝ => x * N) hledger
  have hNzero : N ≠ 0 := ne_of_gt hN
  field_simp [hNzero] at hledger'
  nlinarith

theorem primary_area_upper_bound {N primary principal endpoint reserved : ℝ}
    (hledger : primary + principal + endpoint + reserved = 1 / N)
    (hprincipal : 0 ≤ principal) (hendpoint : 0 ≤ endpoint) (hreserved : 0 ≤ reserved) :
    primary ≤ 1 / N := by
  linarith

/-- An explicit error margin turns the lower ledger estimate into strict
positivity. This is the finite algebraic implication used by the bootstrap. -/
theorem primary_area_positive {N primary principal endpoint reserved
    d endpointAllowance principalError endpointError reservedError : ℝ}
    (hN : 0 < N)
    (hledger : primary + principal + endpoint + reserved = 1 / N)
    (hprincipal : principal ≤ (d + principalError) / N)
    (hendpoint : endpoint ≤ (endpointAllowance + endpointError) / N)
    (hreserved : reserved ≤ reservedError / N)
    (hmargin : d + endpointAllowance + principalError + endpointError + reservedError < 1) :
    0 < primary := by
  have hbound := primary_area_lower_bound hN hledger hprincipal hendpoint hreserved
  have hnum : 0 < 1 - d - endpointAllowance - principalError - endpointError - reservedError := by
    linarith
  exact lt_of_lt_of_le (div_pos hnum hN) hbound

/-- A waiting endpoint with shorter side at most `t` has area at most `t`
times its longer side, hence also at most `t` times its semiperimeter. -/
theorem endpoint_area_from_semiperimeter {W H t : ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H) (ht : H ≤ t) : W * H ≤ t * (W + H) := by
  have ht0 : 0 ≤ t := hH.trans ht
  have hproduct := mul_le_mul_of_nonneg_left ht hW
  have hextra := mul_nonneg ht0 hH
  nlinarith

/-- Summation over finitely many currently waiting endpoints uses only their
short-side bound and the total semiperimeter budget. -/
theorem waiting_endpoint_area_bound {ι : Type*} (s : Finset ι) (W H : ι → ℝ)
    {t perimeterBudget : ℝ} (ht : 0 ≤ t)
    (hW : ∀ i ∈ s, 0 ≤ W i) (hH : ∀ i ∈ s, 0 ≤ H i)
    (hshort : ∀ i ∈ s, H i ≤ t)
    (hbudget : (∑ i ∈ s, (W i + H i)) ≤ perimeterBudget) :
    (∑ i ∈ s, W i * H i) ≤ t * perimeterBudget := by
  calc
    _ ≤ ∑ i ∈ s, t * (W i + H i) := by
      exact Finset.sum_le_sum (fun i hi => endpoint_area_from_semiperimeter
        (hW i hi) (hH i hi) (hshort i hi))
    _ = t * (∑ i ∈ s, (W i + H i)) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hbudget ht

end

end TailPacking.Reservoir
