import ProofFormalization.QuotaObservable

/-!
# Per-job support bounds for the full quota observable

The comparison pool may contain many bins. A single quota mark changes only
the bins retained by that particular job. Outside this support the two
cumulative quota endpoints agree, so the quota is exactly zero for every mark.
-/

namespace TailPacking.QuotaObservable

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

theorem jobObservable_eq_support_sum (count : ℕ) (left right coefficient : Fin count → ℝ)
    (support : Finset (Fin count)) (hoff : ∀ b ∉ support, left b = right b) (u : ℝ) :
    jobObservable count left right coefficient u =
      ∑ b ∈ support, coefficient b * Concentration.binQuota (left b) (right b) u := by
  unfold jobObservable
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro b _ hb
  simp [hoff b hb, Concentration.binQuota]

theorem sparse_jobObservable_difference_bound (count : ℕ) (left right coefficient : Fin count → ℝ)
    (support : Finset (Fin count)) (hoff : ∀ b ∉ support, left b = right b)
    {bound : ℝ} (hbound : 0 ≤ bound) (hcoefficient : ∀ b ∈ support, |coefficient b| ≤ bound)
    (u v : ℝ) :
    |jobObservable count left right coefficient u - jobObservable count left right coefficient v| ≤
      (support.card : ℝ) * bound := by
  rw [jobObservable_eq_support_sum count left right coefficient support hoff u,
    jobObservable_eq_support_sum count left right coefficient support hoff v, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ b ∈ support, |coefficient b * Concentration.binQuota (left b) (right b) u -
        coefficient b * Concentration.binQuota (left b) (right b) v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ support, bound := by
      apply Finset.sum_le_sum
      intro b hb
      rw [← mul_sub, abs_mul]
      have h := mul_le_mul (hcoefficient b hb) (binQuota_difference_bound (left b) (right b) u v)
        (abs_nonneg _) hbound
      simpa only [mul_one] using h
    _ = _ := by simp

theorem sparse_jobObservable_mem_Icc (count : ℕ) (left right coefficient : Fin count → ℝ)
    (support : Finset (Fin count)) (hoff : ∀ b ∉ support, left b = right b)
    {bound supportBound : ℝ} (hbound : 0 ≤ bound)
    (hcard : (support.card : ℝ) ≤ supportBound)
    (hcoefficient : ∀ b ∈ support, |coefficient b| ≤ bound) (u : ℝ) :
    jobObservable count left right coefficient u ∈ Set.Icc
      (jobObservable count left right coefficient 0 - supportBound * bound)
      (jobObservable count left right coefficient 0 + supportBound * bound) := by
  have h := abs_le.mp ((sparse_jobObservable_difference_bound count left right coefficient
    support hoff hbound hcoefficient u 0).trans (mul_le_mul_of_nonneg_right hcard hbound))
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Different jobs have independent marks, whereas all bins of the same job
share one mark. The support bound never counts unrelated bins in the pool. -/
theorem independent_sparse_quota_observable_upper_tail {Ω Job : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (jobs : Finset Job) (count : ℕ)
    (left right coefficient : Job → Fin count → ℝ) (support : Job → Finset (Fin count))
    (hoff : ∀ r ∈ jobs, ∀ b ∉ support r, left r b = right r b) (shift : Job → Ω → ℝ)
    (hindep : iIndepFun shift μ)
    (hlaw : ∀ r, IdentDistrib (shift r) id μ (volume.restrict (Set.Ico (0 : ℝ) 1)))
    {bound supportBound u : ℝ} (hbound : 0 ≤ bound) (hsupportBound : 0 ≤ supportBound) (hu : 0 ≤ u)
    (hcard : ∀ r ∈ jobs, ((support r).card : ℝ) ≤ supportBound)
    (hcoefficient : ∀ r ∈ jobs, ∀ b ∈ support r, |coefficient r b| ≤ bound) :
    μ.real {ω | (∑ r ∈ jobs, ∑ b : Fin count,
        coefficient r b * (right r b - left r b)) + u ≤
      ∑ r ∈ jobs, jobObservable count (left r) (right r) (coefficient r) (shift r ω)} ≤
      Real.exp (-u ^ 2 / (2 * (jobs.card : ℝ) * (supportBound * bound) ^ 2)) := by
  let X : Job → Ω → ℝ := fun r ω =>
    jobObservable count (left r) (right r) (coefficient r) (shift r ω)
  let center : Job → ℝ := fun r => jobObservable count (left r) (right r) (coefficient r) 0
  let radius : ℝ := supportBound * bound
  have hradius : 0 ≤ radius := mul_nonneg hsupportBound hbound
  have hXindep : iIndepFun X μ := hindep.comp
    (fun r => jobObservable count (left r) (right r) (coefficient r))
    (fun r => measurable_jobObservable _ _ _ _)
  have hXmeas : ∀ r ∈ jobs, AEMeasurable (X r) μ := by
    intro r _
    exact (measurable_jobObservable _ _ _ _).comp_aemeasurable (hlaw r).aemeasurable_fst
  have hXbounded : ∀ r ∈ jobs, ∀ᵐ ω ∂μ, X r ω ∈
      Set.Icc (center r - radius) (center r + radius) := by
    intro r hr
    exact Filter.Eventually.of_forall fun ω => sparse_jobObservable_mem_Icc count
      (left r) (right r) (coefficient r) (support r) (hoff r hr) hbound (hcard r hr)
        (hcoefficient r hr) (shift r ω)
  have h := Concentration.independent_bounded_sum_upper_tail μ jobs X
    (fun r => center r - radius) (fun r => center r + radius)
    hXindep hXmeas hXbounded hu
  have hmean (r : Job) : (∫ ω, X r ω ∂μ) =
      ∑ b : Fin count, coefficient r b * (right r b - left r b) :=
    integral_jobObservable μ (shift r) (hlaw r) count (left r) (right r) (coefficient r)
  have hevent : {ω | (∑ r ∈ jobs, ∑ b : Fin count,
        coefficient r b * (right r b - left r b)) + u ≤
      ∑ r ∈ jobs, jobObservable count (left r) (right r) (coefficient r) (shift r ω)} =
      {ω | u ≤ ∑ r ∈ jobs, (X r ω - ∫ z, X r z ∂μ)} := by
    ext ω
    simp only [Set.mem_setOf_eq, Finset.sum_sub_distrib, hmean, X]
    constructor <;> intro h <;> linarith
  rw [hevent]
  have hwidth (r : Job) : center r + radius - (center r - radius) = 2 * radius := by ring
  have hvariance : ((∑ r ∈ jobs,
      ((‖center r + radius - (center r - radius)‖₊ / 2) ^ 2) : ℝ≥0) : ℝ) =
      (jobs.card : ℝ) * radius ^ 2 := by
    rw [NNReal.coe_sum]
    simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, NNReal.coe_ofNat,
      hwidth, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 2 * radius by positivity)]
    have hterm : (2 * radius / 2) ^ 2 = radius ^ 2 := by ring
    simp only [hterm, Finset.sum_const, nsmul_eq_mul]
  rw [hvariance] at h
  convert h using 1
  congr 1
  dsimp [radius]
  ring

/-- A uniform per-job support bound O(N^(2/25)), even in a much larger
comparison pool, gives the intended stretched exponential exponent 7/50. -/
theorem sparse_quota_observable_stretched_exponential {Ω Job : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (jobs : Finset Job) (count : ℕ)
    (left right coefficient : Job → Fin count → ℝ) (support : Job → Finset (Fin count))
    (hoff : ∀ r ∈ jobs, ∀ b ∉ support r, left r b = right r b) (shift : Job → Ω → ℝ)
    (hindep : iIndepFun shift μ)
    (hlaw : ∀ r, IdentDistrib (shift r) id μ (volume.restrict (Set.Ico (0 : ℝ) 1)))
    {N Kjob Kbin Kheight u : ℝ} (hN : 0 < N) (hKjob : 0 < Kjob)
    (hKbin : 0 < Kbin) (hKheight : 0 < Kheight) (hu : 0 < u)
    (hjobs : (jobs.card : ℝ) ≤ Kjob * N ^ (4 / 5 : ℝ))
    (hbins : ∀ r ∈ jobs, ((support r).card : ℝ) ≤ Kbin * N ^ (2 / 25 : ℝ))
    (hcoefficient : ∀ r ∈ jobs, ∀ b ∈ support r,
      |coefficient r b| ≤ Kheight * N ^ (-(11 / 20 : ℝ))) :
    μ.real {ω | (∑ r ∈ jobs, ∑ b : Fin count,
        coefficient r b * (right r b - left r b)) + u ≤
      ∑ r ∈ jobs, jobObservable count (left r) (right r) (coefficient r) (shift r ω)} ≤
      Real.exp (-(u ^ 2 / (2 * Kjob * Kbin ^ 2 * Kheight ^ 2)) * N ^ (7 / 50 : ℝ)) := by
  classical
  by_cases hjzero : jobs = ∅
  · subst jobs
    simp [not_le.mpr hu, Real.exp_nonneg]
  have hjob0 : (0 : ℝ) < jobs.card := by
    exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hjzero))
  have hsupport : 0 < Kbin * N ^ (2 / 25 : ℝ) := by positivity
  have hheight : 0 < Kheight * N ^ (-(11 / 20 : ℝ)) := by positivity
  have h := independent_sparse_quota_observable_upper_tail μ jobs count left right coefficient support
    hoff shift hindep hlaw hheight.le hsupport.le hu.le hbins hcoefficient
  apply h.trans
  apply Real.exp_le_exp.mpr
  have hvariance := quota_variance_power_bound hN hsupport.le hKjob.le hKheight.le hjobs le_rfl
  have hden : 0 < 2 * (jobs.card : ℝ) *
      ((Kbin * N ^ (2 / 25 : ℝ)) * (Kheight * N ^ (-(11 / 20 : ℝ)))) ^ 2 := by positivity
  have hdiv := div_le_div_of_nonneg_left (sq_nonneg u) hden hvariance
  have hrewrite : u ^ 2 /
      ((2 * Kjob * Kbin ^ 2 * Kheight ^ 2) * N ^ (-(7 / 50 : ℝ))) =
      (u ^ 2 / (2 * Kjob * Kbin ^ 2 * Kheight ^ 2)) * N ^ (7 / 50 : ℝ) := by
    rw [Real.rpow_neg hN.le]
    field_simp
  rw [hrewrite] at hdiv
  simpa only [neg_div, neg_mul] using neg_le_neg hdiv

end

end TailPacking.QuotaObservable
