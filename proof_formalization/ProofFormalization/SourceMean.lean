import ProofFormalization.DustArea

/-!
# The leading coefficient 1/p in the source mean envelope

The support interval is enlarged by O(S^(3/4)), not by a fixed proportion.
All finite subsets of this interval share the same upper bound.
-/

namespace TailPacking.SourceMean

open Set MeasureTheory Filter

noncomputable section

theorem finite_power_weight_sum_bound (indices : Finset ℕ) {a b r : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hr : 0 ≤ r)
    (hindices : ∀ i ∈ indices, a ≤ (i : ℝ) ∧ (i : ℝ) ≤ b) :
    (∑ i ∈ indices, (i : ℝ) ^ r) ≤
      ((b + 1) ^ (r + 1) - a ^ (r + 1)) / (r + 1) := by
  have hden : 0 < r + 1 := by linarith
  obtain hempty | hnonempty := indices.eq_empty_or_nonempty
  · subst indices
    simp only [Finset.sum_empty]
    apply div_nonneg _ hden.le
    exact sub_nonneg.mpr (Real.rpow_le_rpow ha.le (by linarith) hden.le)
  let lo := indices.min' hnonempty
  let hi := indices.max' hnonempty
  have hlo : a ≤ (lo : ℝ) := (hindices lo (indices.min'_mem hnonempty)).1
  have hhi : (hi : ℝ) ≤ b := (hindices hi (indices.max'_mem hnonempty)).2
  have hlohi : lo ≤ hi := indices.min'_le_max' hnonempty
  have hsubset : ∀ i ∈ indices, lo ≤ i ∧ i ≤ hi :=
    fun i hi => ⟨indices.min'_le i hi, indices.le_max' i hi⟩
  have hsum := DustArea.finite_sum_le_interval indices hsubset
    (f := fun x : ℝ => x ^ r)
    (by intro x hx; exact Real.rpow_nonneg ((ha.le.trans hlo).trans hx.1) r)
  have hmono : MonotoneOn (fun x : ℝ => x ^ r) (Icc (lo : ℝ) (hi + 1 : ℕ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow ((ha.le.trans hlo).trans hx.1) hxy hr
  have hint := hmono.sum_le_integral_Ico (show lo ≤ hi + 1 by omega)
  rw [Finset.Ico_add_one_right_eq_Icc,
    integral_rpow (Or.inl (show -1 < r by linarith))] at hint
  have hupper : ((hi + 1 : ℕ) : ℝ) ^ (r + 1) ≤ (b + 1) ^ (r + 1) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (show (hi : ℝ) + 1 ≤ b + 1 by linarith)) hden.le
  have hlower : a ^ (r + 1) ≤ (lo : ℝ) ^ (r + 1) := Real.rpow_le_rpow ha.le hlo hden.le
  exact (hsum.trans hint).trans
    (div_le_div_of_nonneg_right (by linarith) hden.le)

def sourceLower (K S : ℝ) : ℝ := 1 - K * S ^ (-(1 / 4 : ℝ))

def sourceUpper (K S : ℝ) : ℝ :=
  (11 / 10 : ℝ) ^ (4 / 5 : ℝ) + K * S ^ (-(1 / 4 : ℝ)) + 1 / S

def meanEnvelope (K Kweight S : ℝ) : ℝ :=
  (1 + Kweight * S ^ (-(1 / 10 : ℝ))) *
    (sourceUpper K S ^ (5 / 4 : ℝ) - sourceLower K S ^ (5 / 4 : ℝ)) /
      ((1 / 10 : ℝ) * (5 / 4 : ℝ))

def positionWeight (Kweight S : ℝ) (i : ℕ) : ℝ :=
  (1 + Kweight * S ^ (-(1 / 10 : ℝ))) * (i : ℝ) ^ (1 / 4 : ℝ) /
    ((1 / 10 : ℝ) * S ^ (5 / 4 : ℝ))

theorem sourceLower_tendsto (K : ℝ) : Tendsto (sourceLower K) atTop (nhds 1) := by
  have hz := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)
  have hK : Tendsto (fun _ : ℝ => K) atTop (nhds K) := tendsto_const_nhds
  have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  simpa only [sourceLower, mul_zero, sub_zero] using h1.sub (hK.mul hz)

theorem sourceUpper_tendsto (K : ℝ) :
    Tendsto (sourceUpper K) atTop (nhds ((11 / 10 : ℝ) ^ (4 / 5 : ℝ))) := by
  have hz := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)
  have hinv : Tendsto (fun S : ℝ => 1 / S) atTop (nhds 0) := by
    simpa only [Real.rpow_neg_one, one_div] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 by norm_num))
  have hK : Tendsto (fun _ : ℝ => K) atTop (nhds K) := tendsto_const_nhds
  have hB : Tendsto (fun _ : ℝ => (11 / 10 : ℝ) ^ (4 / 5 : ℝ)) atTop
      (nhds ((11 / 10 : ℝ) ^ (4 / 5 : ℝ))) := tendsto_const_nhds
  simpa only [sourceUpper, mul_zero, add_zero] using (hB.add (hK.mul hz)).add hinv

theorem meanEnvelope_tendsto (K Kweight : ℝ) :
    Tendsto (meanEnvelope K Kweight) atTop (nhds (4 / 5 : ℝ)) := by
  have hupper := (sourceUpper_tendsto K).rpow_const
    (Or.inr (show (0 : ℝ) ≤ 5 / 4 by norm_num))
  have hlower := (sourceLower_tendsto K).rpow_const
    (Or.inr (show (0 : ℝ) ≤ 5 / 4 by norm_num))
  have hscale : Tendsto (fun S : ℝ => 1 + Kweight * S ^ (-(1 / 10 : ℝ)))
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 10 by norm_num)))
  have h := (hscale.mul (hupper.sub hlower)).div_const ((1 / 10 : ℝ) * (5 / 4 : ℝ))
  have hpower : ((11 / 10 : ℝ) ^ (4 / 5 : ℝ)) ^ (5 / 4 : ℝ) = 11 / 10 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 11 / 10)]
    norm_num
  simpa only [meanEnvelope, hpower, Real.one_rpow, one_mul,
    show ((11 / 10 : ℝ) - 1) / ((1 / 10 : ℝ) * (5 / 4 : ℝ)) = 4 / 5 by norm_num] using h

/-- The sum of weights over any finite support with the paper's sublinear
boundary enlargement is at most the deterministic envelope above. -/
theorem finite_weight_sum_le_envelope (indices : Finset ℕ) {S K Kweight : ℝ}
    (hS : 0 < S) (hK : 0 ≤ K) (hKweight : 0 ≤ Kweight)
    (hlower : 0 < sourceLower K S)
    (hindices : ∀ i ∈ indices,
      S - K * S ^ (3 / 4 : ℝ) ≤ (i : ℝ) ∧
        (i : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * S + K * S ^ (3 / 4 : ℝ)) :
    (∑ i ∈ indices, positionWeight Kweight S i) ≤ meanEnvelope K Kweight S := by
  let a := S - K * S ^ (3 / 4 : ℝ)
  let b := (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * S + K * S ^ (3 / 4 : ℝ)
  have hpower : S * S ^ (-(1 / 4 : ℝ)) = S ^ (3 / 4 : ℝ) := by
    have h := Real.rpow_add hS (1 : ℝ) (-(1 / 4 : ℝ))
    norm_num at h
    exact h.symm
  have haeq : a = S * sourceLower K S := by dsimp [a, sourceLower]; nlinarith [hpower]
  have hbeq : b + 1 = S * sourceUpper K S := by
    dsimp [b, sourceUpper]
    have hrec : S * (1 / S) = 1 := by field_simp
    nlinarith [hpower]
  have ha : 0 < a := by rw [haeq]; positivity
  have hab : a ≤ b := by
    have hB : 1 ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    have he := mul_nonneg hK (Real.rpow_nonneg hS.le (3 / 4 : ℝ))
    dsimp [a, b]
    nlinarith
  have hsum := finite_power_weight_sum_bound indices ha hab
    (show (0 : ℝ) ≤ 1 / 4 by norm_num) hindices
  have hfactor : 0 ≤ (1 + Kweight * S ^ (-(1 / 10 : ℝ))) /
      ((1 / 10 : ℝ) * S ^ (5 / 4 : ℝ)) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hsum hfactor
  have hsumidentity : (∑ i ∈ indices, positionWeight Kweight S i) =
      ((1 + Kweight * S ^ (-(1 / 10 : ℝ))) /
        ((1 / 10 : ℝ) * S ^ (5 / 4 : ℝ))) * (∑ i ∈ indices, (i : ℝ) ^ (1 / 4 : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold positionWeight
    ring
  rw [hsumidentity]
  have hbpositive : 0 ≤ sourceUpper K S := by dsimp [sourceUpper]; positivity
  have hden : S ^ (5 / 4 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hS _)
  convert hscaled using 1
  norm_num
  rw [haeq, hbeq, Real.mul_rpow hS.le hlower.le, Real.mul_rpow hS.le hbpositive]
  unfold meanEnvelope
  field_simp

/-- Uniform form of equation (9.14): the threshold is independent of the
finite support, the finite horizon and any random construction history. -/
theorem eventually_weight_sum_le (K Kweight : ℝ) (hK : 0 ≤ K) (hKweight : 0 ≤ Kweight)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ S₀ : ℝ, 0 < S₀ ∧ ∀ S : ℝ, S₀ ≤ S →
      ∀ indices : Finset ℕ,
        (∀ i ∈ indices, S - K * S ^ (3 / 4 : ℝ) ≤ (i : ℝ) ∧
          (i : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * S + K * S ^ (3 / 4 : ℝ)) →
        (∑ i ∈ indices, positionWeight Kweight S i) ≤ (4 / 5 : ℝ) + epsilon := by
  have hpositive := (tendsto_order.mp (sourceLower_tendsto K)).1 0 (by norm_num)
  have hmean := (meanEnvelope_tendsto K Kweight).eventually_lt_const
    (show (4 / 5 : ℝ) < 4 / 5 + epsilon by linarith)
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp
    (hpositive.and (hmean.and (eventually_gt_atTop (0 : ℝ))))
  refine ⟨max 1 S₀, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro S hS indices hindices
  obtain ⟨hpositive, hmean, hSpos⟩ := hS₀ S ((le_max_right _ _).trans hS)
  exact (finite_weight_sum_le_envelope indices hSpos hK hKweight hpositive hindices).trans hmean.le

end

end TailPacking.SourceMean
