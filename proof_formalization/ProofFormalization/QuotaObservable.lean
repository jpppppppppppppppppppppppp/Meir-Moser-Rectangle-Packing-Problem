import ProofFormalization.BinAllocation

/-!
# The quota-mark stage of the fixed-pool argument

Equation (9.11) is a sum of functions of separate job marks. The observable
remains a real function for every quota outcome, including excessive quotas.
No conditioning on the success of the quotas is used.
-/

namespace TailPacking.QuotaObservable

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

def jobObservable (count : ℕ) (left right coefficient : Fin count → ℝ) (u : ℝ) : ℝ :=
  ∑ b : Fin count, coefficient b * Concentration.binQuota (left b) (right b) u

theorem measurable_jobObservable (count : ℕ) (left right coefficient : Fin count → ℝ) :
    Measurable (jobObservable count left right coefficient) := by
  unfold jobObservable
  apply Finset.measurable_sum
  intro b _
  exact measurable_const.mul (Concentration.measurable_binQuota _ _)

theorem binQuota_difference_bound (left right u v : ℝ) :
    |Concentration.binQuota left right u - Concentration.binQuota left right v| ≤ 1 := by
  have hu := Concentration.binQuota_mem_Icc left right u
  have hv := Concentration.binQuota_mem_Icc left right v
  exact abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩

/-- One shared job mark may affect all retained bins. Their dependence is
retained; only the different jobs will be independent in the concentration step. -/
theorem jobObservable_difference_bound (count : ℕ) (left right coefficient : Fin count → ℝ)
    {bound : ℝ} (hbound : 0 ≤ bound) (hcoefficient : ∀ b, |coefficient b| ≤ bound)
    (u v : ℝ) :
    |jobObservable count left right coefficient u -
      jobObservable count left right coefficient v| ≤ (count : ℝ) * bound := by
  unfold jobObservable
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ b : Fin count, |coefficient b * Concentration.binQuota (left b) (right b) u -
        coefficient b * Concentration.binQuota (left b) (right b) v| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin count, bound := by
      apply Finset.sum_le_sum
      intro b _
      rw [← mul_sub, abs_mul]
      have h := mul_le_mul (hcoefficient b) (binQuota_difference_bound (left b) (right b) u v)
        (abs_nonneg _) hbound
      simpa only [mul_one] using h
    _ = _ := by simp

theorem jobObservable_mem_Icc (count : ℕ) (left right coefficient : Fin count → ℝ)
    {bound : ℝ} (hbound : 0 ≤ bound) (hcoefficient : ∀ b, |coefficient b| ≤ bound)
    (u : ℝ) :
    jobObservable count left right coefficient u ∈ Set.Icc
      (jobObservable count left right coefficient 0 - (count : ℝ) * bound)
      (jobObservable count left right coefficient 0 + (count : ℝ) * bound) := by
  have h := abs_le.mp (jobObservable_difference_bound count left right coefficient
    hbound hcoefficient u 0)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem integral_jobObservable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (shift : Ω → ℝ)
    (hlaw : IdentDistrib shift id μ (volume.restrict (Set.Ico (0 : ℝ) 1)))
    (count : ℕ) (left right coefficient : Fin count → ℝ) :
    (∫ ω, jobObservable count left right coefficient (shift ω) ∂μ) =
      ∑ b : Fin count, coefficient b * (right b - left b) := by
  have hint (b : Fin count) : Integrable
      (fun ω => coefficient b * Concentration.binQuota (left b) (right b) (shift ω)) μ := by
    apply Integrable.const_mul
    apply Integrable.of_mem_Icc (⌊right b - left b⌋ : ℝ) ((⌊right b - left b⌋ : ℝ) + 1)
    · exact (Concentration.measurable_binQuota _ _).comp_aemeasurable hlaw.aemeasurable_fst
    · exact Filter.Eventually.of_forall (fun ω => Concentration.binQuota_mem_Icc _ _ _)
  unfold jobObservable
  rw [integral_finset_sum _ (fun b _ => hint b)]
  apply Finset.sum_congr rfl
  intro b _
  rw [integral_const_mul, Concentration.uniform_binQuota_mean μ shift _ _ hlaw]

/-- A concentration bound for the actual mean of the algebraic observable
on independent uniform job marks. The numerical constant is a factor four
weaker than using the shortest possible oscillation interval, which leaves
the paper's unspecified exponential rate and exponent unchanged. -/
theorem independent_quota_observable_upper_tail {Ω Job : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (jobs : Finset Job) (count : ℕ)
    (left right coefficient : Job → Fin count → ℝ) (shift : Job → Ω → ℝ)
    (hindep : iIndepFun shift μ)
    (hlaw : ∀ r, IdentDistrib (shift r) id μ (volume.restrict (Set.Ico (0 : ℝ) 1)))
    {bound u : ℝ} (hbound : 0 ≤ bound) (hu : 0 ≤ u)
    (hcoefficient : ∀ r ∈ jobs, ∀ b, |coefficient r b| ≤ bound) :
    μ.real {ω | (∑ r ∈ jobs, ∑ b : Fin count,
        coefficient r b * (right r b - left r b)) + u ≤
      ∑ r ∈ jobs, jobObservable count (left r) (right r) (coefficient r) (shift r ω)} ≤
      Real.exp (-u ^ 2 / (2 * (jobs.card : ℝ) * ((count : ℝ) * bound) ^ 2)) := by
  let X : Job → Ω → ℝ := fun r ω =>
    jobObservable count (left r) (right r) (coefficient r) (shift r ω)
  let center : Job → ℝ := fun r => jobObservable count (left r) (right r) (coefficient r) 0
  let radius : ℝ := (count : ℝ) * bound
  have hradius : 0 ≤ radius := mul_nonneg (Nat.cast_nonneg count) hbound
  have hXindep : iIndepFun X μ := hindep.comp
    (fun r => jobObservable count (left r) (right r) (coefficient r))
    (fun r => measurable_jobObservable _ _ _ _)
  have hXmeas : ∀ r ∈ jobs, AEMeasurable (X r) μ := by
    intro r _
    exact (measurable_jobObservable _ _ _ _).comp_aemeasurable (hlaw r).aemeasurable_fst
  have hXbounded : ∀ r ∈ jobs, ∀ᵐ ω ∂μ, X r ω ∈
      Set.Icc (center r - radius) (center r + radius) := by
    intro r hr
    exact Filter.Eventually.of_forall fun ω => jobObservable_mem_Icc count
      (left r) (right r) (coefficient r) hbound (hcoefficient r hr) (shift r ω)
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

/-- The power calculation behind equation (9.16), with all constants and
positivity conditions explicit. Counts are expressed in the target scale N. -/
theorem quota_variance_power_bound {N jobCount binCount Kjob Kbin Kheight : ℝ}
    (hN : 0 < N) (hbin : 0 ≤ binCount)
    (hKjob : 0 ≤ Kjob) (hKheight : 0 ≤ Kheight)
    (hjobs : jobCount ≤ Kjob * N ^ (4 / 5 : ℝ))
    (hbins : binCount ≤ Kbin * N ^ (2 / 25 : ℝ)) :
    2 * jobCount * (binCount * (Kheight * N ^ (-(11 / 20 : ℝ)))) ^ 2 ≤
      (2 * Kjob * Kbin ^ 2 * Kheight ^ 2) * N ^ (-(7 / 50 : ℝ)) := by
  have hheight : 0 ≤ Kheight * N ^ (-(11 / 20 : ℝ)) := by positivity
  have hradius : binCount * (Kheight * N ^ (-(11 / 20 : ℝ))) ≤
      (Kbin * N ^ (2 / 25 : ℝ)) * (Kheight * N ^ (-(11 / 20 : ℝ))) :=
    mul_le_mul_of_nonneg_right hbins hheight
  have hradius0 : 0 ≤ binCount * (Kheight * N ^ (-(11 / 20 : ℝ))) :=
    mul_nonneg hbin hheight
  have hsquare := pow_le_pow_left₀ hradius0 hradius 2
  have hmajor : 2 * jobCount * (binCount * (Kheight * N ^ (-(11 / 20 : ℝ)))) ^ 2 ≤
      2 * (Kjob * N ^ (4 / 5 : ℝ)) *
        ((Kbin * N ^ (2 / 25 : ℝ)) * (Kheight * N ^ (-(11 / 20 : ℝ)))) ^ 2 := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left hjobs (by norm_num)) hsquare
      (sq_nonneg _) (by positivity)
  have hpower : N ^ (4 / 5 : ℝ) * (N ^ (2 / 25 : ℝ) * N ^ (-(11 / 20 : ℝ))) ^ 2 =
      N ^ (-(7 / 50 : ℝ)) := by
    rw [← Real.rpow_add hN, ← Real.rpow_mul_natCast hN.le, ← Real.rpow_add hN]
    norm_num
  calc
    _ ≤ _ := hmajor
    _ = (2 * Kjob * Kbin ^ 2 * Kheight ^ 2) *
        (N ^ (4 / 5 : ℝ) * (N ^ (2 / 25 : ℝ) * N ^ (-(11 / 20 : ℝ))) ^ 2) := by ring
    _ = _ := by rw [hpower]

/-- The fixed-pool quota-mark deviation has the paper's target exponent 7/50
once the deterministic job-count and retained-bin-count estimates are supplied.
Those estimates are explicit geometric inputs, not probability assumptions. -/
theorem quota_observable_stretched_exponential {Ω Job : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (jobs : Finset Job) (count : ℕ)
    (left right coefficient : Job → Fin count → ℝ) (shift : Job → Ω → ℝ)
    (hindep : iIndepFun shift μ)
    (hlaw : ∀ r, IdentDistrib (shift r) id μ (volume.restrict (Set.Ico (0 : ℝ) 1)))
    {N Kjob Kbin Kheight u : ℝ} (hN : 0 < N) (hKjob : 0 < Kjob)
    (hKbin : 0 < Kbin) (hKheight : 0 < Kheight) (hu : 0 < u)
    (hjobs : (jobs.card : ℝ) ≤ Kjob * N ^ (4 / 5 : ℝ))
    (hbins : (count : ℝ) ≤ Kbin * N ^ (2 / 25 : ℝ))
    (hcoefficient : ∀ r ∈ jobs, ∀ b,
      |coefficient r b| ≤ Kheight * N ^ (-(11 / 20 : ℝ))) :
    μ.real {ω | (∑ r ∈ jobs, ∑ b : Fin count,
        coefficient r b * (right r b - left r b)) + u ≤
      ∑ r ∈ jobs, jobObservable count (left r) (right r) (coefficient r) (shift r ω)} ≤
      Real.exp (-(u ^ 2 / (2 * Kjob * Kbin ^ 2 * Kheight ^ 2)) * N ^ (7 / 50 : ℝ)) := by
  classical
  by_cases hjzero : jobs = ∅
  · subst jobs
    simp [not_le.mpr hu, Real.exp_nonneg]
  by_cases hbzero : count = 0
  · subst count
    simp [jobObservable, not_le.mpr hu, Real.exp_nonneg]
  have hjob0 : (0 : ℝ) < jobs.card := by
    exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hjzero))
  have hbin0 : (0 : ℝ) < count := by exact_mod_cast (Nat.pos_of_ne_zero hbzero)
  have hheight : 0 < Kheight * N ^ (-(11 / 20 : ℝ)) := by positivity
  have h := independent_quota_observable_upper_tail μ jobs count left right coefficient shift
    hindep hlaw hheight.le hu.le hcoefficient
  apply h.trans
  apply Real.exp_le_exp.mpr
  have hvariance := quota_variance_power_bound hN hbin0.le
    hKjob.le hKheight.le hjobs hbins
  have hden : 0 < 2 * (jobs.card : ℝ) *
      ((count : ℝ) * (Kheight * N ^ (-(11 / 20 : ℝ)))) ^ 2 := by positivity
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
