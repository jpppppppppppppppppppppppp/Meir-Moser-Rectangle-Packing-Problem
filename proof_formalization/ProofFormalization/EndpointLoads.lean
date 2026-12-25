import ProofFormalization.SourceBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The actual two-child endpoint load

The two children use one shared split mark.  No independence between siblings
is introduced.  `splitLaw` is the probability measure with density 15 on [1/3,2/5].
-/
namespace TailPacking.Endpoints

open Set MeasureTheory
open scoped ENNReal

noncomputable def splitLaw : Measure ℝ :=
  (15 : ℝ≥0∞) • volume.restrict (Icc (1 / 3 : ℝ) (2 / 5 : ℝ))

instance splitLaw_isProbabilityMeasure : IsProbabilityMeasure splitLaw := by
  constructor
  norm_num [splitLaw, Measure.smul_apply, Measure.restrict_apply, Real.volume_Icc ]
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 15)]
  norm_num
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

noncomputable def endpointLoad (N : ℕ) (H e θ : ℝ) : ℝ :=
  Jobs.fractionalLoad N H (θ * e) + Jobs.fractionalLoad N H ((1 - θ) * e)

theorem endpointLoad_nonneg (N : ℕ) (H e θ : ℝ) : 0 ≤ endpointLoad N H e θ :=
  add_nonneg (Jobs.fractionalLoad_nonneg _ _ _) (Jobs.fractionalLoad_nonneg _ _ _)

theorem measurable_endpointLoad (N : ℕ) (H e : ℝ) : Measurable (endpointLoad N H e) := by
  unfold endpointLoad
  exact ((Jobs.measurable_fractionalLoad N).comp
    (measurable_const.prodMk (measurable_id.mul_const e))).add
    ((Jobs.measurable_fractionalLoad N).comp
      (measurable_const.prodMk ((measurable_const.sub measurable_id).mul_const e)))

/-- A bounded nonnegative measurable function supported on an interval is integrable,
and every restricted integral is bounded by height times interval length. -/
theorem integral_le_support_interval (f : ℝ → ℝ) (l r C : ℝ) (hf : Measurable f)
    (hlr : l ≤ r) (_hC : 0 ≤ C) (hpos : ∀ x, 0 ≤ f x) (hbound : ∀ x, f x ≤ C)
    (hsupport : ∀ x, x ∉ Icc l r → f x = 0) (E : Set ℝ) :
    Integrable f ∧ (∫ x in E, f x) ≤ C * (r - l) := by
  classical
  let g := (Icc l r).indicator (fun _ : ℝ => C)
  have hgi : Integrable g := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hfg : ∀ x, f x ≤ g x := by
    intro x
    by_cases hx : x ∈ Icc l r
    · simpa only [g, Set.indicator_of_mem hx] using hbound x
    · simp only [g, Set.indicator_of_notMem hx, hsupport x hx, le_refl]
  have hfi : Integrable f := hgi.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall (by
    intro x
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hpos x)] using hfg x))
  refine ⟨hfi, ?_⟩
  calc
    (∫ x in E, f x) ≤ ∫ x, f x := setIntegral_le_integral hfi (Filter.Eventually.of_forall hpos)
    _ ≤ ∫ x, g x := integral_mono hfi hgi hfg
    _ = C * (r - l) := by
      rw [integral_indicator_const C measurableSet_Icc]
      simp only [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlr), smul_eq_mul]
      ring

/-- Both affine marginal height maps have the required compact support bounds. -/
theorem child_integral_bounds (N : ℕ) (H e ε : ℝ) (hH : 0 ≤ H) (he : 0 < e)
    (hε : 0 ≤ ε)
    (hload : ∀ h : ℝ, Jobs.fractionalLoad N H h ≤
      (1 + ε) * H * (N : ℝ) ^ (1 / 4 : ℝ) / (1 / 10 : ℝ)) :
    Integrable (fun θ : ℝ => Jobs.fractionalLoad N H (θ * e)) ∧
    Integrable (fun θ : ℝ => Jobs.fractionalLoad N H ((1 - θ) * e)) ∧
    (∫ θ in Icc (1 / 3 : ℝ) (2 / 5 : ℝ), endpointLoad N H e θ) ≤
      2 * ((1 + ε) * H * (N : ℝ) ^ (1 / 4 : ℝ) / (1 / 10 : ℝ)) *
        ((1 / 10 : ℝ) * (N : ℝ) ^ (-(5 / 4 : ℝ)) / e) := by
  let A := Windows.windowFunction 1 N
  let B := Windows.windowFunction (11 / 10) N
  let C := (1 + ε) * H * (N : ℝ) ^ (1 / 4 : ℝ) / (1 / 10 : ℝ)
  have hAB : A ≤ B := Sources.windowFunction_order N
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hA : Measurable (fun θ : ℝ => Jobs.fractionalLoad N H (θ * e)) :=
    (Jobs.measurable_fractionalLoad N).comp (measurable_const.prodMk (measurable_id.mul_const e))
  have hB : Measurable (fun θ : ℝ => Jobs.fractionalLoad N H ((1 - θ) * e)) :=
    (Jobs.measurable_fractionalLoad N).comp
      (measurable_const.prodMk ((measurable_const.sub measurable_id).mul_const e))
  obtain ⟨hi1, hb1⟩ := integral_le_support_interval
    (fun θ : ℝ => Jobs.fractionalLoad N H (θ * e)) (A / e) (B / e) C hA
    (div_le_div_of_nonneg_right hAB he.le) hC (fun _ => Jobs.fractionalLoad_nonneg _ _ _)
    (fun θ => hload (θ * e)) (by
      intro θ hθ
      have hn : N ∉ Windows.admissible (θ * e) := by
        intro hn
        exact hθ ⟨(div_le_iff₀ he).mpr hn.2.1, (le_div_iff₀ he).mpr hn.2.2⟩
      simp only [Jobs.fractionalLoad, if_neg hn]) (Icc (1 / 3 : ℝ) (2 / 5 : ℝ))
  obtain ⟨hi2, hb2⟩ := integral_le_support_interval
    (fun θ : ℝ => Jobs.fractionalLoad N H ((1 - θ) * e)) (1 - B / e) (1 - A / e) C hB
    (by have := div_le_div_of_nonneg_right hAB he.le; linarith) hC
    (fun _ => Jobs.fractionalLoad_nonneg _ _ _) (fun θ => hload ((1 - θ) * e)) (by
      intro θ hθ
      have hn : N ∉ Windows.admissible ((1 - θ) * e) := by
        intro hn
        have hlo := (div_le_iff₀ he).mpr hn.2.1
        have hhi := (le_div_iff₀ he).mpr hn.2.2
        exact hθ ⟨by linarith, by linarith⟩
      simp only [Jobs.fractionalLoad, if_neg hn]) (Icc (1 / 3 : ℝ) (2 / 5 : ℝ))
  have hgap : B / e - A / e = (1 / 10 : ℝ) * (N : ℝ) ^ (-(5 / 4 : ℝ)) / e := by
    rw [← sub_div, Sources.windowFunction_gap]
  refine ⟨hi1, hi2, ?_⟩
  unfold endpointLoad
  rw [integral_add hi1.restrict hi2.restrict]
  dsimp [C] at hb1 hb2
  have heq : (1 - A / e) - (1 - B / e) = B / e - A / e := by ring
  rw [heq] at hb2
  rw [hgap] at hb1 hb2
  linarith

/-- The mean of a fresh cut, under its actual continuous uniform law. -/
theorem eventually_endpointLoad_mean_le :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ H : ℝ, 0 ≤ H → ∀ e : ℝ, 0 < e →
      Integrable (endpointLoad N H e) splitLaw ∧
        (∫ θ, endpointLoad N H e θ ∂splitLaw) ≤ 21 * H := by
  obtain ⟨N₁, hN₁⟩ := Sources.eventually_fractionalLoad_upper (1 / 20) (by norm_num)
  refine ⟨max 1 N₁, ?_⟩
  intro N hN H hH e he
  have hn1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨hi1, hi2, hb⟩ := child_integral_bounds N H e (1 / 20) hH he (by norm_num)
    (hN₁ N ((le_max_right _ _).trans hN) H hH)
  have hi : Integrable (endpointLoad N H e) := hi1.add hi2
  refine ⟨hi.restrict.smul_measure (by norm_num), ?_⟩
  rw [splitLaw, integral_smul_measure]
  norm_num only [ENNReal.toReal_ofNat, smul_eq_mul]
  by_cases hex : ∃ θ ∈ Icc (1 / 3 : ℝ) (2 / 5 : ℝ),
      N ∈ Windows.admissible (θ * e) ∨ N ∈ Windows.admissible ((1 - θ) * e)
  · obtain ⟨θ, hθ, helig⟩ := hex
    have hlow := Sources.windowFunction_one_lower N hn1
    have hheight : 1 / (N : ℝ) ≤ (2 / 3 : ℝ) * e := by
      rcases helig with helig | helig
      · have h := mul_le_mul_of_nonneg_right (show θ ≤ (2 / 3 : ℝ) by linarith [hθ.2]) he.le
        exact (hlow.trans helig.2.1).trans h
      · have h := mul_le_mul_of_nonneg_right (show 1 - θ ≤ (2 / 3 : ℝ) by linarith [hθ.1]) he.le
        exact (hlow.trans helig.2.1).trans h
    have hen : (3 / 2 : ℝ) ≤ e * (N : ℝ) := by
      have h := (div_le_iff₀ hn0).mp hheight
      nlinarith
    have hpow : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(5 / 4 : ℝ)) = 1 / N := by
      rw [← Real.rpow_add hn0]
      norm_num [Real.rpow_neg_one]
    have heq : 15 * (2 * ((1 + (1 / 20 : ℝ)) * H * (N : ℝ) ^ (1 / 4 : ℝ) / (1 / 10 : ℝ)) *
        ((1 / 10 : ℝ) * (N : ℝ) ^ (-(5 / 4 : ℝ)) / e)) =
        (63 / 2 : ℝ) * H / (e * (N : ℝ)) := by
      calc
        _ = (63 / 2 : ℝ) * H *
            ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(5 / 4 : ℝ))) / e := by ring
        _ = _ := by rw [hpow]; ring
    calc
      _ ≤ 15 * (2 * ((1 + (1 / 20 : ℝ)) * H * (N : ℝ) ^ (1 / 4 : ℝ) / (1 / 10 : ℝ)) *
          ((1 / 10 : ℝ) * (N : ℝ) ^ (-(5 / 4 : ℝ)) / e)) :=
        mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = (63 / 2 : ℝ) * H / (e * (N : ℝ)) := heq
      _ ≤ 21 * H := (div_le_iff₀ (mul_pos he hn0)).mpr (by
        nlinarith [mul_le_mul_of_nonneg_right hen hH])
  · have hz : (∫ θ in Icc (1 / 3 : ℝ) (2 / 5 : ℝ), endpointLoad N H e θ) = 0 := by
      calc
        _ = ∫ _θ in Icc (1 / 3 : ℝ) (2 / 5 : ℝ), (0 : ℝ) :=
          setIntegral_congr_fun measurableSet_Icc (by
            intro θ hθ
            have h1 : N ∉ Windows.admissible (θ * e) := fun hh => hex ⟨θ, hθ, Or.inl hh⟩
            have h2 : N ∉ Windows.admissible ((1 - θ) * e) := fun hh => hex ⟨θ, hθ, Or.inr hh⟩
            simp only [endpointLoad, Jobs.fractionalLoad, if_neg h1, if_neg h2, add_zero])
        _ = 0 := by simp
    rw [hz, mul_zero]
    positivity

/-- A reserve converts child eligibility into a deterministic bound on the parent height. -/
theorem parent_height_bound (N : ℕ) (hN : 1 ≤ N) (H e β : ℝ) (hH : 0 ≤ H)
    (hreserve : (1 / 8 : ℝ) * H ^ (5 / 4 : ℝ) ≤ e) (hβ : (1 / 3 : ℝ) ≤ β)
    (helig : N ∈ Windows.admissible (β * e))
    (hupper : Windows.windowFunction (11 / 10) N ≤ 2 / (N : ℝ)) :
    H ≤ 48 * (N : ℝ) ^ (-(4 / 5 : ℝ)) := by
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have he : 0 ≤ e := (show 0 ≤ (1 / 8 : ℝ) * H ^ (5 / 4 : ℝ) by positivity).trans hreserve
  have hb := mul_le_mul_of_nonneg_right hβ he
  have heN : e ≤ 6 / (N : ℝ) := by
    apply (le_div_iff₀ hn0).mpr
    have hh := (le_div_iff₀ hn0).mp (helig.2.2.trans hupper)
    nlinarith [mul_le_mul_of_nonneg_right hb hn0.le]
  have hpow : H ^ (5 / 4 : ℝ) ≤ 48 / (N : ℝ) := by
    apply (le_div_iff₀ hn0).mpr
    have hh := (le_div_iff₀ hn0).mp heN
    nlinarith [mul_le_mul_of_nonneg_right hreserve hn0.le]
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hH (5 / 4 : ℝ)) hpow
    (show (0 : ℝ) ≤ 4 / 5 by norm_num)
  have hcancel : (H ^ (5 / 4 : ℝ)) ^ (4 / 5 : ℝ) = H := by
    rw [← Real.rpow_mul hH]; norm_num
  rw [hcancel, Real.div_rpow (by norm_num : (0 : ℝ) ≤ 48) hn0.le] at hroot
  have h48 : (48 : ℝ) ^ (4 / 5 : ℝ) ≤ 48 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 48)
      (by norm_num : (4 / 5 : ℝ) ≤ 1)
  calc
    H ≤ (48 : ℝ) ^ (4 / 5 : ℝ) / (N : ℝ) ^ (4 / 5 : ℝ) := hroot
    _ ≤ 48 / (N : ℝ) ^ (4 / 5 : ℝ) := div_le_div_of_nonneg_right h48 (by positivity)
    _ = _ := by rw [Real.rpow_neg hn0.le]; ring

/-- The siblings are bounded together, under their actual shared mark. -/
theorem eventually_endpointLoad_upper :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ H : ℝ, 0 ≤ H → ∀ e : ℝ,
      (1 / 8 : ℝ) * H ^ (5 / 4 : ℝ) ≤ e →
      ∀ θ ∈ Icc (1 / 3 : ℝ) (2 / 5 : ℝ),
        0 ≤ endpointLoad N H e θ ∧
          endpointLoad N H e θ ≤ 1920 * (N : ℝ) ^ (-(11 / 20 : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := Sources.eventually_fractionalLoad_upper 1 (by norm_num)
  obtain ⟨N₂, hN₂⟩ := Sources.eventually_windowFunction_upper_two
  refine ⟨max 1 (max N₁ N₂), ?_⟩
  intro N hN H hH e hreserve θ hθ
  have hn1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hnrest := (le_max_right _ _).trans hN
  have hupper := hN₂ N ((le_max_right _ _).trans hnrest)
  have hload := hN₁ N ((le_max_left _ _).trans hnrest) H hH
  have hchild : ∀ β : ℝ, (1 / 3 : ℝ) ≤ β →
      Jobs.fractionalLoad N H (β * e) ≤ 960 * (N : ℝ) ^ (-(11 / 20 : ℝ)) := by
    intro β hβ
    by_cases helig : N ∈ Windows.admissible (β * e)
    · have hparent := parent_height_bound N hn1 H e β hH hreserve hβ helig hupper
      have hp : (N : ℝ) ^ (-(4 / 5 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ) =
          (N : ℝ) ^ (-(11 / 20 : ℝ)) := by rw [← Real.rpow_add hn0]; norm_num
      calc
        _ ≤ (1 + (1 : ℝ)) * H * (N : ℝ) ^ (1 / 4 : ℝ) / (1 / 10 : ℝ) := hload _
        _ ≤ (1 + (1 : ℝ)) * (48 * (N : ℝ) ^ (-(4 / 5 : ℝ))) *
            (N : ℝ) ^ (1 / 4 : ℝ) / (1 / 10 : ℝ) := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hparent (by norm_num)) (by positivity)) (by norm_num)
        _ = _ := by calc
          _ = 960 * ((N : ℝ) ^ (-(4 / 5 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
          _ = _ := by rw [hp]
    · simp only [Jobs.fractionalLoad, if_neg helig]
      positivity
  have hfirst := hchild θ hθ.1
  have hsecond := hchild (1 - θ) (by linarith [hθ.2])
  exact ⟨endpointLoad_nonneg N H e θ, by unfold endpointLoad; linarith⟩

end TailPacking.Endpoints
