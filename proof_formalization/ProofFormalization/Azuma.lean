import Mathlib

/-!
# Conditional interval bounds and Azuma--Hoeffding

The lower endpoint of the interval may depend on past information. The width
is deterministic. Conditional exponential bounds are proved from this interval
condition and the zero conditional mean, not assumed.
-/

namespace TailPacking.Azuma

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

/-- A centered variable supported in a past-measurable interval of length
`width` is globally bounded by `width` almost surely. -/
theorem centered_interval_global_bounds {Sample : Type*} [full : MeasurableSpace Sample]
    (prob : Measure Sample) [IsProbabilityMeasure prob] {past : MeasurableSpace Sample}
    (hpast : past ≤ full) {increment lower : Sample → ℝ} {width : ℝ}
    (hint : Integrable increment prob) (hlower : Measurable[past] lower)
    (hinterval : ∀ᵐ sample ∂prob,
      increment sample ∈ Set.Icc (lower sample) (lower sample + width))
    (hcentered : prob[increment | past] =ᵐ[prob] 0) :
    (∀ᵐ sample ∂prob, lower sample ∈ Set.Icc (-width) 0) ∧
    (∀ᵐ sample ∂prob, increment sample ∈ Set.Icc (-width) width) := by
  have hlowerInt : Integrable lower prob := by
    apply (hint.norm.add (integrable_const width)).mono'
      (hlower.mono hpast le_rfl).aestronglyMeasurable
    filter_upwards [hinterval] with sample hs
    change |lower sample| ≤ |increment sample| + width
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2,
      le_abs_self (increment sample), neg_abs_le (increment sample)]
  have hlow := condExp_mono (m := past) hlowerInt hint (hinterval.mono fun _ hs => hs.1)
  have hupp := condExp_mono (m := past) hint (hlowerInt.add (integrable_const width))
    (hinterval.mono fun _ hs => hs.2)
  rw [condExp_of_stronglyMeasurable hpast hlower.stronglyMeasurable hlowerInt] at hlow
  change prob[increment | past] ≤ᵐ[prob] prob[fun sample => lower sample + width | past] at hupp
  rw [condExp_of_stronglyMeasurable hpast (hlower.add_const width).stronglyMeasurable
    (hlowerInt.add (integrable_const width))] at hupp
  have hends : ∀ᵐ sample ∂prob, lower sample ∈ Set.Icc (-width) 0 := by
    filter_upwards [hlow, hupp, hcentered] with sample hlo hhi hc
    simp only [Pi.zero_apply] at hc
    rw [hc] at hlo hhi
    exact ⟨by linarith, hlo⟩
  refine ⟨hends, ?_⟩
  filter_upwards [hends, hinterval] with sample he hs
  exact ⟨by linarith [he.1, hs.1], by linarith [he.2, hs.2]⟩

/-- Conditional distributions leave a past-measurable real observable fixed.
The proof uses the diagonal representation of the conditional kernel. -/
theorem past_value_constant_under_condKernel {Sample : Type*}
    [full : MeasurableSpace Sample] [StandardBorelSpace Sample]
    (prob : Measure Sample) [IsProbabilityMeasure prob] {past : MeasurableSpace Sample}
    (hpast : past ≤ full) {observable : Sample → ℝ} (hmeas : Measurable[past] observable) :
    ∀ᵐ sample ∂(prob.trim hpast), ∀ᵐ later ∂(condExpKernel (mΩ := full) prob past sample),
      observable later = observable sample := by
  refine Measure.ae_ae_of_ae_compProd
    (μ := prob.trim hpast) (κ := condExpKernel (mΩ := full) prob past)
    (p := fun pair : Sample × Sample => observable pair.2 = observable pair.1) ?_
  rw [compProd_trim_condExpKernel (mΩ := full) hpast]
  have hdiag : @Measurable Sample (Sample × Sample) full (past.prod full)
      (fun sample => (sample, sample)) :=
    (measurable_id'' hpast).prodMk measurable_id
  have hevent : @MeasurableSet (Sample × Sample) (past.prod full)
      {pair | observable pair.2 = observable pair.1} :=
    measurableSet_eq_fun
      ((hmeas.mono hpast le_rfl).comp (@measurable_snd Sample Sample past full))
      (hmeas.comp (@measurable_fst Sample Sample past full))
  exact (ae_map_iff (mα := full) (mβ := past.prod full)
    (@Measurable.aemeasurable Sample (Sample × Sample) full (past.prod full)
      (fun sample => (sample, sample)) prob hdiag) hevent).mpr (ae_of_all prob fun _ => rfl)

/-- Conditional Hoeffding's lemma for a random, past-measurable interval.
No conditional moment-generating-function bound appears among the hypotheses. -/
theorem conditional_hoeffding_of_interval {Sample : Type*}
    [full : MeasurableSpace Sample] [StandardBorelSpace Sample]
    (prob : Measure Sample) [IsProbabilityMeasure prob] {past : MeasurableSpace Sample}
    (hpast : past ≤ full) {increment lower : Sample → ℝ} {width : ℝ}
    (hmeas : Measurable[full] increment) (hint : Integrable increment prob)
    (hlower : Measurable[past] lower)
    (hinterval : ∀ᵐ sample ∂prob,
      increment sample ∈ Set.Icc (lower sample) (lower sample + width))
    (hcentered : prob[increment | past] =ᵐ[prob] 0) :
    HasCondSubgaussianMGF past hpast increment ((‖width‖₊ / 2) ^ 2) prob := by
  obtain ⟨_, hglobal⟩ := centered_interval_global_bounds (full := full) prob hpast hint hlower hinterval hcentered
  have hkernelInterval : ∀ᵐ sample ∂(prob.trim hpast),
      ∀ᵐ later ∂(condExpKernel (mΩ := full) prob past sample),
        increment later ∈ Set.Icc (lower later) (lower later + width) := by
    apply Measure.ae_ae_of_ae_comp
      (μ := prob.trim hpast) (κ := condExpKernel (mΩ := full) prob past)
    rwa [condExpKernel_comp_trim (mΩ := full) hpast]
  have hconstant := past_value_constant_under_condKernel (full := full) prob hpast hlower
  have hcenteredTrim : prob[increment | past] =ᵐ[prob.trim hpast] 0 :=
    StronglyMeasurable.ae_eq_trim_of_stronglyMeasurable hpast
      stronglyMeasurable_condExp stronglyMeasurable_zero hcentered
  have hmeanKernel := condExp_ae_eq_trim_integral_condExpKernel (mΩ := full) hpast hint
  constructor
  · intro tilt
    rw [condExpKernel_comp_trim (mΩ := full) hpast]
    exact integrable_exp_mul_of_mem_Icc hmeas.aemeasurable hglobal
  · filter_upwards [hkernelInterval, hconstant, hcenteredTrim, hmeanKernel]
      with sample hi hc hz hm
    have hlocalBounds : ∀ᵐ later ∂(condExpKernel (mΩ := full) prob past sample),
        increment later ∈ Set.Icc (lower sample) (lower sample + width) := by
      filter_upwards [hi, hc] with later hb he
      simpa only [he] using hb
    have hlocalMean : (∫ later, increment later ∂condExpKernel (mΩ := full) prob past sample) = 0 := by
      rw [← hm, hz]
      rfl
    have hlocalMGF := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (μ := condExpKernel (mΩ := full) prob past sample)
      hmeas.aemeasurable hlocalBounds hlocalMean
    simpa only [add_sub_cancel_left] using hlocalMGF.mgf_le

/-- Successive conditional sub-Gaussian increments add their parameters. The
indexing convention observes increment `j` at time `j+1` and conditions on time `j`. -/
theorem sum_hasSubgaussianMGF_of_conditional {Sample : Type*}
    [full : MeasurableSpace Sample] [StandardBorelSpace Sample]
    (prob : Measure Sample) [IsProbabilityMeasure prob] (filtration : Filtration ℕ full)
    (increment : ℕ → Sample → ℝ) (parameter : ℕ → ℝ≥0) (time : ℕ)
    (hadapted : ∀ j < time, Measurable[filtration (j + 1)] (increment j))
    (hconditional : ∀ j < time,
      HasCondSubgaussianMGF (filtration j) (filtration.le j) (increment j) (parameter j) prob) :
    HasSubgaussianMGF (fun sample => ∑ j ∈ Finset.range time, increment j sample)
      (∑ j ∈ Finset.range time, parameter j) prob := by
  induction time with
  | zero => simp
  | succ time ih =>
      have hprevious := ih (fun j hj => hadapted j (by omega))
        (fun j hj => hconditional j (by omega))
      have hpreviousMeas : Measurable[filtration time]
          (fun sample => ∑ j ∈ Finset.range time, increment j sample) := by
        apply Finset.measurable_fun_sum
        intro j hj
        exact (hadapted j (by have := Finset.mem_range.mp hj; omega)).mono
          (filtration.mono (by have := Finset.mem_range.mp hj; omega)) le_rfl
      have hsum := HasSubgaussianMGF.add_of_hasCondSubgaussianMGF (filtration.le time)
        (hprevious.trim (filtration.le time) hpreviousMeas)
        (hconditional time (Nat.lt_succ_self time))
      simpa only [Finset.sum_range_succ, Pi.add_apply] using hsum

/-- The nonnegative-real parameter sum is one quarter of the real squared
interval-width budget. The identity also holds when every width is zero. -/
theorem interval_parameter_sum (width : ℕ → ℝ) (time : ℕ) :
    ((∑ j ∈ Finset.range time, ((‖width j‖₊ / 2) ^ 2)) : ℝ≥0) =
      (∑ j ∈ Finset.range time, width j ^ 2) / 4 := by
  simp only [NNReal.coe_sum, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat,
    coe_nnnorm, Real.norm_eq_abs, div_pow, sq_abs]
  rw [Finset.sum_div]
  norm_num

/-- Azuma--Hoeffding with a past-measurable random interval at each step.
The only stochastic assumptions are integrability, adaptation, interval support
and zero conditional mean. -/
theorem conditional_interval_azuma {Sample : Type*}
    [full : MeasurableSpace Sample] [StandardBorelSpace Sample]
    (prob : Measure Sample) [IsProbabilityMeasure prob] (filtration : Filtration ℕ full)
    (increment lower : ℕ → Sample → ℝ) (width : ℕ → ℝ) (time : ℕ)
    (hadapted : ∀ j < time, Measurable[filtration (j + 1)] (increment j))
    (hintegrable : ∀ j < time, Integrable (increment j) prob)
    (hlower : ∀ j < time, Measurable[filtration j] (lower j))
    (hinterval : ∀ j < time, ∀ᵐ sample ∂prob,
      increment j sample ∈ Set.Icc (lower j sample) (lower j sample + width j))
    (hcentered : ∀ j < time, prob[increment j | filtration j] =ᵐ[prob] 0)
    {deviation : ℝ} (hdeviation : 0 ≤ deviation) :
    prob.real {sample | deviation ≤ ∑ j ∈ Finset.range time, increment j sample} ≤
      Real.exp (-2 * deviation ^ 2 / (∑ j ∈ Finset.range time, width j ^ 2)) := by
  have hconditional : ∀ j < time, HasCondSubgaussianMGF (filtration j) (filtration.le j)
      (increment j) ((‖width j‖₊ / 2) ^ 2) prob := by
    intro j hj
    exact conditional_hoeffding_of_interval prob (filtration.le j)
      ((hadapted j hj).mono (filtration.le (j + 1)) le_rfl)
      (hintegrable j hj) (hlower j hj) (hinterval j hj) (hcentered j hj)
  have hsum := sum_hasSubgaussianMGF_of_conditional prob filtration increment
    (fun j => (‖width j‖₊ / 2) ^ 2) time hadapted hconditional
  have htail := hsum.measure_ge_le hdeviation
  rw [interval_parameter_sum] at htail
  convert htail using 1
  congr 1
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- If the total squared interval width is zero, a strictly positive deviation
has probability zero; this handles the degenerate denominator separately. -/
theorem conditional_interval_zero_width {Sample : Type*}
    [full : MeasurableSpace Sample] [StandardBorelSpace Sample]
    (prob : Measure Sample) [IsProbabilityMeasure prob] (filtration : Filtration ℕ full)
    (increment lower : ℕ → Sample → ℝ) (width : ℕ → ℝ) (time : ℕ)
    (hadapted : ∀ j < time, Measurable[filtration (j + 1)] (increment j))
    (hintegrable : ∀ j < time, Integrable (increment j) prob)
    (hlower : ∀ j < time, Measurable[filtration j] (lower j))
    (hinterval : ∀ j < time, ∀ᵐ sample ∂prob,
      increment j sample ∈ Set.Icc (lower j sample) (lower j sample + width j))
    (hcentered : ∀ j < time, prob[increment j | filtration j] =ᵐ[prob] 0)
    (hzero : (∑ j ∈ Finset.range time, width j ^ 2) = 0)
    {deviation : ℝ} (hdeviation : 0 < deviation) :
    prob.real {sample | deviation ≤ ∑ j ∈ Finset.range time, increment j sample} = 0 := by
  have hconditional : ∀ j < time, HasCondSubgaussianMGF (filtration j) (filtration.le j)
      (increment j) ((‖width j‖₊ / 2) ^ 2) prob := by
    intro j hj
    exact conditional_hoeffding_of_interval prob (filtration.le j)
      ((hadapted j hj).mono (filtration.le (j + 1)) le_rfl)
      (hintegrable j hj) (hlower j hj) (hinterval j hj) (hcentered j hj)
  have hsum := sum_hasSubgaussianMGF_of_conditional prob filtration increment
    (fun j => (‖width j‖₊ / 2) ^ 2) time hadapted hconditional
  have hparameter : (∑ j ∈ Finset.range time, ((‖width j‖₊ / 2) ^ 2)) = (0 : ℝ≥0) := by
    apply NNReal.coe_injective
    simpa only [hzero, zero_div, NNReal.coe_zero] using interval_parameter_sum width time
  rw [hparameter] at hsum
  have hae := hsum.ae_eq_zero_of_hasSubgaussianMGF_zero
  have hevent : {sample | deviation ≤ ∑ j ∈ Finset.range time, increment j sample} =ᵐ[prob]
      (∅ : Set Sample) := by
    filter_upwards [hae] with sample hs
    apply propext
    change (deviation ≤ ∑ j ∈ Finset.range time, increment j sample) ↔ False
    change (∑ j ∈ Finset.range time, increment j sample) = 0 at hs
    rw [hs]
    simp only [not_le.mpr hdeviation, iff_self]
  rw [measureReal_congr hevent, measureReal_empty]

end TailPacking.Azuma
