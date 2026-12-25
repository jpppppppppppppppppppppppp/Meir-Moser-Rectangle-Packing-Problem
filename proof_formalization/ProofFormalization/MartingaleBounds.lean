import Mathlib

/-!
# Exponential bounds with a predictable mean budget

The intended application is the finite-horizon inequality of Lemma 8.2.
All intermediate estimates below are proved, not postulated.
-/

namespace TailPacking.MartingaleBounds

open MeasureTheory ProbabilityTheory

/-- The factorial comparison used in the Bernstein exponential remainder. -/
theorem factorial_ge_two_mul_three_pow (n : ℕ) : 2 * 3 ^ n ≤ (n + 2).factorial := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      calc
        2 * 3 ^ (n + 1) = 3 * (2 * 3 ^ n) := by ring
        _ ≤ 3 * (n + 2).factorial := Nat.mul_le_mul_left 3 ih
        _ ≤ (n + 3) * (n + 2).factorial := Nat.mul_le_mul_right _ (by omega)
        _ = (n + 1 + 2).factorial := by
          simpa only [Nat.add_assoc] using (Nat.factorial_succ (n + 2)).symm

/-- The exact scalar exponential remainder behind the denominator `1 - x/3`. -/
theorem exp_remainder_le_bernstein {x : ℝ} (hx : 0 ≤ x) (hx3 : x < 3) :
    Real.exp x - 1 - x ≤ x ^ 2 / (2 * (1 - x / 3)) := by
  have hexp : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  have htail : HasSum (fun n : ℕ => x ^ (n + 2) / ((n + 2).factorial : ℝ))
      (Real.exp x - 1 - x) := by
    convert (hasSum_nat_add_iff' 2).mpr hexp using 1
    norm_num [Finset.sum_range_succ]
    ring
  have hgeo := (hasSum_geometric_of_abs_lt_one
    (show |x / 3| < 1 by rw [abs_of_nonneg (by positivity)]; linarith)).mul_left (x ^ 2 / 2)
  have hcomparison : ∀ n : ℕ,
      x ^ (n + 2) / ((n + 2).factorial : ℝ) ≤ (x ^ 2 / 2) * (x / 3) ^ n := by
    intro n
    have hfac : (2 : ℝ) * 3 ^ n ≤ ((n + 2).factorial : ℝ) := by
      exact_mod_cast factorial_ge_two_mul_three_pow n
    calc
      _ ≤ x ^ (n + 2) / (2 * 3 ^ n) :=
        div_le_div_of_nonneg_left (pow_nonneg hx _) (by positivity) hfac
      _ = (x ^ 2 / 2) * (x / 3) ^ n := by rw [pow_add, div_pow]; ring
  convert hasSum_le hcomparison htail hgeo using 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The secant-line bound for the exponential on a nonnegative bounded interval. -/
theorem exp_le_chord {b z : ℝ} (hb : 0 < b) (hz : z ∈ Set.Icc (0 : ℝ) b)
    (tilt : ℝ) :
    Real.exp (tilt * z) ≤ 1 + ((Real.exp (tilt * b) - 1) / b) * z := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (tilt * b))
    (show 0 ≤ 1 - z / b by have := (div_le_one hb).mpr hz.2; linarith)
    (div_nonneg hz.1 hb.le) (by ring)
  simp only [smul_eq_mul, Real.exp_zero, mul_zero, zero_add] at h
  calc
    Real.exp (tilt * z) = Real.exp (z / b * (tilt * b)) := by
      congr 1
      field_simp
    _ ≤ (1 - z / b) * 1 + z / b * Real.exp (tilt * b) := h
    _ = 1 + (Real.exp (tilt * b) - 1) / b * z := by ring

/-- A conditional expectation preserves the interval bounds of a bounded variable. -/
theorem condMean_mem_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {Z : Ω → ℝ} {b : ℝ} (hZ : AEMeasurable Z μ)
    (hbound : ∀ᵐ ω ∂μ, Z ω ∈ Set.Icc (0 : ℝ) b) :
    ∀ᵐ ω ∂μ, (μ[Z | m]) ω ∈ Set.Icc (0 : ℝ) b := by
  have hnonneg := condExp_nonneg (m := m) (hbound.mono fun _ h => h.1)
  have hupper := condExp_mono (m := m) (Integrable.of_mem_Icc 0 b hZ hbound)
    (integrable_const b) (hbound.mono fun _ h => h.2)
  rw [condExp_const hm] at hupper
  filter_upwards [hnonneg, hupper] with ω hlo hhi
  exact ⟨hlo, hhi⟩

/-- The coefficient of the conditional mean in the exponential compensator. -/
noncomputable def bernsteinRate (b tilt : ℝ) : ℝ :=
  tilt + tilt ^ 2 * b / (2 * (1 - tilt * b / 3))

theorem bernsteinRate_nonneg {b tilt : ℝ} (hb : 0 ≤ b) (htilt : 0 ≤ tilt)
    (hsmall : tilt * b < 3) : 0 ≤ bernsteinRate b tilt := by
  unfold bernsteinRate
  have hden : 0 < 2 * (1 - tilt * b / 3) := by linarith
  positivity

/-- The scalar bound used before taking conditional expectation. -/
theorem exp_le_one_add_bernsteinRate {b tilt z : ℝ} (hb : 0 < b)
    (htilt : 0 ≤ tilt) (hsmall : tilt * b < 3) (hz : z ∈ Set.Icc (0 : ℝ) b) :
    Real.exp (tilt * z) ≤ 1 + bernsteinRate b tilt * z := by
  have hrem := exp_remainder_le_bernstein (mul_nonneg htilt hb.le) hsmall
  have hcoeff : (Real.exp (tilt * b) - 1) / b ≤ bernsteinRate b tilt := by
    apply (div_le_iff₀ hb).mpr
    have heq : (tilt * b) ^ 2 / (2 * (1 - tilt * b / 3)) =
        (tilt ^ 2 * b / (2 * (1 - tilt * b / 3))) * b := by ring
    rw [heq] at hrem
    unfold bernsteinRate
    nlinarith
  exact (exp_le_chord hb hz tilt).trans
    (by nlinarith [mul_le_mul_of_nonneg_right hcoeff hz.1])

/-- The exponential factor for one bounded nonnegative increment has conditional
expectation at most one after compensation by its conditional mean. -/
theorem conditional_compensated_exp_le_one {Sample : Type*}
    {full : MeasurableSpace Sample} (prob : Measure Sample) [IsProbabilityMeasure prob]
    {past : MeasurableSpace Sample} (hpast : past ≤ full)
    {increment : Sample → ℝ} {b tilt : ℝ}
    (hmeas : AEMeasurable increment prob)
    (hbound : ∀ᵐ sample ∂prob, increment sample ∈ Set.Icc (0 : ℝ) b)
    (hb : 0 < b) (htilt : 0 ≤ tilt) (hsmall : tilt * b < 3) :
    prob[fun sample => Real.exp (tilt * increment sample -
      bernsteinRate b tilt * (prob[increment | past]) sample) | past] ≤ᵐ[prob] 1 := by
  let rate := bernsteinRate b tilt
  let mean := prob[increment | past]
  have hrate : 0 ≤ rate := bernsteinRate_nonneg hb.le htilt hsmall
  have hint : Integrable increment prob := Integrable.of_mem_Icc 0 b hmeas hbound
  have hmean : ∀ᵐ sample ∂prob, mean sample ∈ Set.Icc (0 : ℝ) b :=
    condMean_mem_Icc prob hpast hmeas hbound
  have hmeanMeas : Measurable[past] mean := stronglyMeasurable_condExp.measurable
  have hexpMeas : AEMeasurable (fun sample => Real.exp (tilt * increment sample)) prob := by
    fun_prop
  have hexpInt : Integrable (fun sample => Real.exp (tilt * increment sample)) prob :=
    Integrable.of_mem_Icc 0 (Real.exp (tilt * b)) hexpMeas <| hbound.mono fun sample hs =>
      ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 htilt)⟩
  have hlinearInt : Integrable (fun sample => 1 + rate * increment sample) prob :=
    (integrable_const 1).add (hint.const_mul rate)
  have hupper := condExp_mono (m := past) hexpInt hlinearInt
    (hbound.mono fun sample hs => exp_le_one_add_bernsteinRate hb htilt hsmall hs)
  have hlinear : prob[fun sample => 1 + rate * increment sample | past] =ᵐ[prob]
      (fun sample => 1 + rate * mean sample) := by
    have hadd := condExp_add (integrable_const (1 : ℝ)) (hint.const_mul rate) past
    have hmul := condExp_smul (μ := prob) rate increment past
    filter_upwards [hadd, hmul] with sample ha hm
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, condExp_const hpast] at ha hm
    change (prob[fun sample => 1 + rate * increment sample | past]) sample = _ at ha
    change (prob[fun sample => rate * increment sample | past]) sample = _ at hm
    rw [ha, hm]
  let discount : Sample → ℝ := fun sample => Real.exp (-rate * mean sample)
  have hdiscountMeas : Measurable[past] discount := (measurable_const.mul hmeanMeas).exp
  have hdiscountBound : ∀ᵐ sample ∂prob, ‖discount sample‖ ≤ (1 : ℝ) := by
    filter_upwards [hmean] with sample hs
    change ‖Real.exp (-rate * mean sample)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
  have hpull := condExp_stronglyMeasurable_mul_of_bound hpast
    hdiscountMeas.stronglyMeasurable hexpInt 1 hdiscountBound
  have heq : (fun sample => Real.exp (tilt * increment sample - rate * mean sample)) =
      discount * (fun sample => Real.exp (tilt * increment sample)) := by
    funext sample
    simp only [Pi.mul_apply, discount, ← Real.exp_add]
    congr 1
    ring
  change prob[fun sample => Real.exp (tilt * increment sample - rate * mean sample) | past] ≤ᵐ[prob] 1
  rw [heq]
  filter_upwards [hpull, hupper, hlinear] with sample hp hu hl
  simp only [Pi.mul_apply] at hp
  rw [hp]
  have hdiscountNonneg : 0 ≤ discount sample := (Real.exp_pos _).le
  calc
    discount sample * (prob[fun sample => Real.exp (tilt * increment sample) | past]) sample ≤
        discount sample * (1 + rate * mean sample) :=
      mul_le_mul_of_nonneg_left (by simpa only [hl] using hu) hdiscountNonneg
    _ ≤ discount sample * Real.exp (rate * mean sample) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (rate * mean sample)])
        hdiscountNonneg
    _ = 1 := by
      dsimp [discount]
      rw [← Real.exp_add]
      rw [show -rate * mean sample + rate * mean sample = 0 by ring, Real.exp_zero]

/-- The cumulative exponential process compensated by the predictable means. -/
noncomputable def compensatedProcess {Sample : Type*} {full : MeasurableSpace Sample}
    (prob : Measure Sample) (filtration : Filtration ℕ full)
    (increment : ℕ → Sample → ℝ) (b tilt : ℝ) (time : ℕ) (sample : Sample) : ℝ :=
  Real.exp (∑ j ∈ Finset.range time,
    (tilt * increment j sample - bernsteinRate b tilt * (prob[increment j | filtration j]) sample))

theorem compensatedProcess_succ {Sample : Type*} {full : MeasurableSpace Sample}
    (prob : Measure Sample) (filtration : Filtration ℕ full)
    (increment : ℕ → Sample → ℝ) (b tilt : ℝ) (time : ℕ) :
    compensatedProcess prob filtration increment b tilt (time + 1) =
      (fun sample => compensatedProcess prob filtration increment b tilt time sample *
        Real.exp (tilt * increment time sample - bernsteinRate b tilt *
          (prob[increment time | filtration time]) sample)) := by
  funext sample
  simp only [compensatedProcess, Finset.sum_range_succ, Real.exp_add]

theorem compensatedProcess_measurable {Sample : Type*} {full : MeasurableSpace Sample}
    (prob : Measure Sample) (filtration : Filtration ℕ full)
    (increment : ℕ → Sample → ℝ) (b tilt : ℝ) (time : ℕ)
    (hadapted : ∀ j < time, Measurable[filtration (j + 1)] (increment j)) :
    Measurable[filtration time] (compensatedProcess prob filtration increment b tilt time) := by
  apply Measurable.exp
  apply Finset.measurable_fun_sum
  intro j hj
  have hjlt : j < time := Finset.mem_range.mp hj
  have hx : Measurable[filtration time] (increment j) :=
    (hadapted j hjlt).mono (filtration.mono (by omega)) le_rfl
  have hm : Measurable[filtration time] (prob[increment j | filtration j]) :=
    stronglyMeasurable_condExp.measurable.mono (filtration.mono (by omega)) le_rfl
  exact (measurable_const.mul hx).sub (measurable_const.mul hm)

/-- A deterministic almost-everywhere bound supplies all integrability needed
for the compensated process; its magnitude never exceeds `exp(time * tilt * b)`. -/
theorem compensatedProcess_norm_bound {Sample : Type*} {full : MeasurableSpace Sample}
    (prob : Measure Sample) [IsProbabilityMeasure prob] (filtration : Filtration ℕ full)
    (increment : ℕ → Sample → ℝ) {b tilt : ℝ} (time : ℕ)
    (hadapted : ∀ j < time, Measurable[filtration (j + 1)] (increment j))
    (hbound : ∀ j < time, ∀ᵐ sample ∂prob, increment j sample ∈ Set.Icc (0 : ℝ) b)
    (hb : 0 < b) (htilt : 0 ≤ tilt) (hsmall : tilt * b < 3) :
    ∀ᵐ sample ∂prob, ‖compensatedProcess prob filtration increment b tilt time sample‖ ≤
      Real.exp ((time : ℝ) * (tilt * b)) := by
  have hmeans : ∀ j < time, ∀ᵐ sample ∂prob,
      (prob[increment j | filtration j]) sample ∈ Set.Icc (0 : ℝ) b := by
    intro j hj
    exact condMean_mem_Icc prob (filtration.le j)
      ((hadapted j hj).mono (filtration.le (j + 1)) le_rfl).aemeasurable (hbound j hj)
  have hxall := (Finset.eventually_all (Finset.range time)).mpr
    (fun j hj => hbound j (Finset.mem_range.mp hj))
  have hmall := (Finset.eventually_all (Finset.range time)).mpr
    (fun j hj => hmeans j (Finset.mem_range.mp hj))
  filter_upwards [hxall, hmall] with sample hx hm
  rw [compensatedProcess, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ ∑ _j ∈ Finset.range time, tilt * b := by
      apply Finset.sum_le_sum
      intro j hj
      have hrate := bernsteinRate_nonneg hb.le htilt hsmall
      nlinarith [mul_le_mul_of_nonneg_left (hx j hj).2 htilt,
        mul_nonneg hrate (hm j hj).1]
    _ = (time : ℝ) * (tilt * b) := by simp

theorem compensatedProcess_integrable {Sample : Type*} {full : MeasurableSpace Sample}
    (prob : Measure Sample) [IsProbabilityMeasure prob] (filtration : Filtration ℕ full)
    (increment : ℕ → Sample → ℝ) {b tilt : ℝ} (time : ℕ)
    (hadapted : ∀ j < time, Measurable[filtration (j + 1)] (increment j))
    (hbound : ∀ j < time, ∀ᵐ sample ∂prob, increment j sample ∈ Set.Icc (0 : ℝ) b)
    (hb : 0 < b) (htilt : 0 ≤ tilt) (hsmall : tilt * b < 3) :
    Integrable (compensatedProcess prob filtration increment b tilt time) prob := by
  exact (integrable_const (Real.exp ((time : ℝ) * (tilt * b)))).mono'
    ((compensatedProcess_measurable prob filtration increment b tilt time hadapted).mono
      (filtration.le time) le_rfl).aestronglyMeasurable
    (compensatedProcess_norm_bound prob filtration increment time hadapted hbound hb htilt hsmall)

/-- The compensated exponential is an actual Mathlib supermartingale. -/
theorem compensatedProcess_supermartingale {Sample : Type*} {full : MeasurableSpace Sample}
    (prob : Measure Sample) [IsProbabilityMeasure prob] (filtration : Filtration ℕ full)
    (increment : ℕ → Sample → ℝ) {b tilt : ℝ}
    (hadapted : ∀ j, Measurable[filtration (j + 1)] (increment j))
    (hbound : ∀ j, ∀ᵐ sample ∂prob, increment j sample ∈ Set.Icc (0 : ℝ) b)
    (hb : 0 < b) (htilt : 0 ≤ tilt) (hsmall : tilt * b < 3) :
    Supermartingale (compensatedProcess prob filtration increment b tilt) filtration prob := by
  apply supermartingale_nat
  · intro time
    exact (compensatedProcess_measurable prob filtration increment b tilt time
      (fun j _ => hadapted j)).stronglyMeasurable
  · intro time
    exact compensatedProcess_integrable prob filtration increment time
      (fun j _ => hadapted j) (fun j _ => hbound j) hb htilt hsmall
  · intro time
    let factor : Sample → ℝ := fun sample => Real.exp (tilt * increment time sample -
      bernsteinRate b tilt * (prob[increment time | filtration time]) sample)
    have hmeas : AEMeasurable (increment time) prob :=
      ((hadapted time).mono (filtration.le (time + 1)) le_rfl).aemeasurable
    have hm := condMean_mem_Icc prob (filtration.le time) hmeas (hbound time)
    have hfactorMeas : AEMeasurable factor prob := by
      have hmeanMeas : Measurable (prob[increment time | filtration time]) :=
        stronglyMeasurable_condExp.measurable.mono (filtration.le time) le_rfl
      dsimp [factor]
      fun_prop
    have hfactorInt : Integrable factor prob :=
      Integrable.of_mem_Icc 0 (Real.exp (tilt * b)) hfactorMeas <| by
        filter_upwards [hbound time, hm] with sample hx hm
        refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩
        have hrate := bernsteinRate_nonneg hb.le htilt hsmall
        nlinarith [mul_le_mul_of_nonneg_left hx.2 htilt, mul_nonneg hrate hm.1]
    have hpull := condExp_stronglyMeasurable_mul_of_bound (filtration.le time)
      (compensatedProcess_measurable prob filtration increment b tilt time
        (fun j _ => hadapted j)).stronglyMeasurable hfactorInt
      (Real.exp ((time : ℝ) * (tilt * b)))
      (compensatedProcess_norm_bound prob filtration increment time
        (fun j _ => hadapted j) (fun j _ => hbound j) hb htilt hsmall)
    have hcond := conditional_compensated_exp_le_one prob (filtration.le time)
      hmeas (hbound time) hb htilt hsmall
    rw [compensatedProcess_succ]
    change prob[compensatedProcess prob filtration increment b tilt time * factor |
      filtration time] ≤ᵐ[prob] compensatedProcess prob filtration increment b tilt time
    filter_upwards [hpull, hcond] with sample hp hc
    simp only [Pi.mul_apply] at hp
    rw [hp]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hc

theorem compensatedProcess_integral_le_one {Sample : Type*} {full : MeasurableSpace Sample}
    (prob : Measure Sample) [IsProbabilityMeasure prob] (filtration : Filtration ℕ full)
    (increment : ℕ → Sample → ℝ) {b tilt : ℝ}
    (hadapted : ∀ j, Measurable[filtration (j + 1)] (increment j))
    (hbound : ∀ j, ∀ᵐ sample ∂prob, increment j sample ∈ Set.Icc (0 : ℝ) b)
    (hb : 0 < b) (htilt : 0 ≤ tilt) (hsmall : tilt * b < 3) (time : ℕ) :
    (∫ sample, compensatedProcess prob filtration increment b tilt time sample ∂prob) ≤ 1 := by
  have hsuper := compensatedProcess_supermartingale prob filtration increment hadapted hbound
    hb htilt hsmall
  have h := hsuper.setIntegral_le (i := 0) (j := time) (Nat.zero_le time) MeasurableSet.univ
  simpa [compensatedProcess] using h

/-- Chernoff's estimate for the centered sum using a pathwise predictable mean
budget. The probability estimate is derived from the proved supermartingale. -/
theorem predictable_mean_chernoff {Sample : Type*} {full : MeasurableSpace Sample}
    (prob : Measure Sample) [IsProbabilityMeasure prob] (filtration : Filtration ℕ full)
    (increment : ℕ → Sample → ℝ) {b tilt meanBudget deviation : ℝ} (time : ℕ)
    (hadapted : ∀ j, Measurable[filtration (j + 1)] (increment j))
    (hbound : ∀ j, ∀ᵐ sample ∂prob, increment j sample ∈ Set.Icc (0 : ℝ) b)
    (hbudget : ∀ᵐ sample ∂prob,
      (∑ j ∈ Finset.range time, (prob[increment j | filtration j]) sample) ≤ meanBudget)
    (hb : 0 < b) (htilt : 0 ≤ tilt) (hsmall : tilt * b < 3) :
    prob.real {sample | deviation ≤ ∑ j ∈ Finset.range time,
      (increment j sample - (prob[increment j | filtration j]) sample)} ≤
      Real.exp (-tilt * deviation +
        tilt ^ 2 * b * meanBudget / (2 * (1 - tilt * b / 3))) := by
  let correction : ℝ := tilt ^ 2 * b / (2 * (1 - tilt * b / 3))
  have hcorrection : 0 ≤ correction := by
    have hden : 0 < 2 * (1 - tilt * b / 3) := by linarith
    dsimp [correction]
    positivity
  let threshold := Real.exp (tilt * deviation - correction * meanBudget)
  have hthreshold : 0 < threshold := Real.exp_pos _
  have hprocessInt := compensatedProcess_integrable prob filtration increment time
    (fun j _ => hadapted j) (fun j _ => hbound j) hb htilt hsmall
  have hintegral := compensatedProcess_integral_le_one prob filtration increment
    hadapted hbound hb htilt hsmall time
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all prob fun sample => (Real.exp_pos _).le) hprocessInt threshold
  change threshold * prob.real {sample |
      threshold ≤ compensatedProcess prob filtration increment b tilt time sample} ≤
    ∫ sample, compensatedProcess prob filtration increment b tilt time sample ∂prob at hmarkov
  have hsubset : {sample | deviation ≤ ∑ j ∈ Finset.range time,
        (increment j sample - (prob[increment j | filtration j]) sample)} ≤ᵐ[prob]
      {sample | threshold ≤ compensatedProcess prob filtration increment b tilt time sample} := by
    filter_upwards [hbudget] with sample hs
    intro hdev
    change Real.exp (tilt * deviation - correction * meanBudget) ≤ _
    apply Real.exp_le_exp.mpr
    have hfirst := mul_le_mul_of_nonneg_left hdev htilt
    have hsecond := mul_le_mul_of_nonneg_left hs hcorrection
    simp only [Finset.sum_sub_distrib] at hfirst
    change tilt * deviation - correction * meanBudget ≤
      ∑ j ∈ Finset.range time,
        (tilt * increment j sample - bernsteinRate b tilt * (prob[increment j | filtration j]) sample)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, bernsteinRate]
    change tilt * deviation - correction * meanBudget ≤
      tilt * (∑ j ∈ Finset.range time, increment j sample) -
      (tilt + correction) * (∑ j ∈ Finset.range time, (prob[increment j | filtration j]) sample)
    nlinarith
  have hprobmono : prob.real {sample | deviation ≤ ∑ j ∈ Finset.range time,
        (increment j sample - (prob[increment j | filtration j]) sample)} ≤
      prob.real {sample | threshold ≤ compensatedProcess prob filtration increment b tilt time sample} :=
    ENNReal.toReal_mono (by finiteness) (measure_mono_ae hsubset)
  calc
    _ ≤ prob.real {sample | threshold ≤ compensatedProcess prob filtration increment b tilt time sample} :=
      hprobmono
    _ ≤ 1 / threshold := (le_div_iff₀ hthreshold).mpr (by nlinarith)
    _ = _ := by
      dsimp [threshold]
      rw [one_div, ← Real.exp_neg]
      congr 1
      dsimp [correction]
      ring

/-- Bernstein's optimized predictable-mean bound in the positive-parameter case. -/
theorem predictable_mean_bernstein_pos {Sample : Type*} {full : MeasurableSpace Sample}
    (prob : Measure Sample) [IsProbabilityMeasure prob] (filtration : Filtration ℕ full)
    (increment : ℕ → Sample → ℝ) {b meanBudget deviation : ℝ} (time : ℕ)
    (hadapted : ∀ j, Measurable[filtration (j + 1)] (increment j))
    (hbound : ∀ j, ∀ᵐ sample ∂prob, increment j sample ∈ Set.Icc (0 : ℝ) b)
    (hbudget : ∀ᵐ sample ∂prob,
      (∑ j ∈ Finset.range time, (prob[increment j | filtration j]) sample) ≤ meanBudget)
    (hb : 0 < b) (hmeanBudget : 0 < meanBudget) (hdeviation : 0 < deviation) :
    prob.real {sample | deviation ≤ ∑ j ∈ Finset.range time,
      (increment j sample - (prob[increment j | filtration j]) sample)} ≤
      Real.exp (-deviation ^ 2 / (2 * (b * meanBudget + b * deviation / 3))) := by
  let varianceBound := b * meanBudget + b * deviation / 3
  have hvariance : 0 < varianceBound := by dsimp [varianceBound]; positivity
  let tilt := deviation / varianceBound
  have htilt : 0 < tilt := div_pos hdeviation hvariance
  have hsmall : tilt * b < 3 := by
    dsimp [tilt]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hvariance).mpr
    dsimp [varianceBound]
    nlinarith [mul_pos hb hmeanBudget]
  have h := predictable_mean_chernoff prob filtration increment (deviation := deviation)
    time hadapted hbound hbudget hb htilt.le hsmall
  convert h using 1
  congr 1
  have hden : 1 - tilt * b / 3 ≠ 0 := by linarith
  dsimp [tilt, varianceBound] at hden ⊢
  field_simp
  ring

/-- A finite family is extended by zero after the requested horizon. This makes
the all-time supermartingale theorem usable without adding all-time hypotheses. -/
theorem predictable_mean_bernstein_finite_pos {Sample : Type*} {full : MeasurableSpace Sample}
    (prob : Measure Sample) [IsProbabilityMeasure prob] (filtration : Filtration ℕ full)
    (increment : ℕ → Sample → ℝ) {b meanBudget deviation : ℝ} (time : ℕ)
    (hadapted : ∀ j < time, Measurable[filtration (j + 1)] (increment j))
    (hbound : ∀ j < time, ∀ᵐ sample ∂prob, increment j sample ∈ Set.Icc (0 : ℝ) b)
    (hbudget : ∀ᵐ sample ∂prob,
      (∑ j ∈ Finset.range time, (prob[increment j | filtration j]) sample) ≤ meanBudget)
    (hb : 0 < b) (hmeanBudget : 0 < meanBudget) (hdeviation : 0 < deviation) :
    prob.real {sample | deviation ≤ ∑ j ∈ Finset.range time,
      (increment j sample - (prob[increment j | filtration j]) sample)} ≤
      Real.exp (-deviation ^ 2 / (2 * (b * meanBudget + b * deviation / 3))) := by
  let truncated : ℕ → Sample → ℝ := fun j => if j < time then increment j else 0
  have htruncatedEq : ∀ j < time, truncated j = increment j := by
    intro j hj
    simp only [truncated, if_pos hj]
  have htruncatedAdapted : ∀ j, Measurable[filtration (j + 1)] (truncated j) := by
    intro j
    by_cases hj : j < time
    · rw [htruncatedEq j hj]
      exact hadapted j hj
    · simp only [truncated, if_neg hj]
      exact measurable_const
  have htruncatedBound : ∀ j, ∀ᵐ sample ∂prob, truncated j sample ∈ Set.Icc (0 : ℝ) b := by
    intro j
    by_cases hj : j < time
    · rw [htruncatedEq j hj]
      exact hbound j hj
    · exact ae_of_all prob fun sample => by simp [truncated, hj, hb.le]
  have hmeanEq (sample : Sample) :
      (∑ j ∈ Finset.range time, (prob[truncated j | filtration j]) sample) =
      ∑ j ∈ Finset.range time, (prob[increment j | filtration j]) sample := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [htruncatedEq j (Finset.mem_range.mp hj)]
  have hsumEq (sample : Sample) :
      (∑ j ∈ Finset.range time,
        (truncated j sample - (prob[truncated j | filtration j]) sample)) =
      ∑ j ∈ Finset.range time,
        (increment j sample - (prob[increment j | filtration j]) sample) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [htruncatedEq j (Finset.mem_range.mp hj)]
  have htruncatedBudget : ∀ᵐ sample ∂prob,
      (∑ j ∈ Finset.range time, (prob[truncated j | filtration j]) sample) ≤ meanBudget := by
    simpa only [hmeanEq] using hbudget
  have h := predictable_mean_bernstein_pos prob filtration truncated time htruncatedAdapted
    htruncatedBound htruncatedBudget hb hmeanBudget hdeviation
  simpa only [hsumEq] using h

/-- A zero predictable-mean budget forces both the total increment and the
total predictable mean to vanish almost surely. -/
theorem sums_zero_of_zero_meanBudget {Sample : Type*} {full : MeasurableSpace Sample}
    (prob : Measure Sample) [IsProbabilityMeasure prob] (filtration : Filtration ℕ full)
    (increment : ℕ → Sample → ℝ) {b : ℝ} (time : ℕ)
    (hadapted : ∀ j < time, Measurable[filtration (j + 1)] (increment j))
    (hbound : ∀ j < time, ∀ᵐ sample ∂prob, increment j sample ∈ Set.Icc (0 : ℝ) b)
    (hbudget : ∀ᵐ sample ∂prob,
      (∑ j ∈ Finset.range time, (prob[increment j | filtration j]) sample) ≤ 0) :
    (fun sample => ∑ j ∈ Finset.range time, increment j sample) =ᵐ[prob] 0 ∧
    (fun sample => ∑ j ∈ Finset.range time,
      (prob[increment j | filtration j]) sample) =ᵐ[prob] 0 := by
  have hint : ∀ j < time, Integrable (increment j) prob := by
    intro j hj
    exact Integrable.of_mem_Icc 0 b
      ((hadapted j hj).mono (filtration.le (j + 1)) le_rfl).aemeasurable (hbound j hj)
  have hmeanNonneg : ∀ j < time, 0 ≤ᵐ[prob] prob[increment j | filtration j] := by
    intro j hj
    exact condExp_nonneg ((hbound j hj).mono fun sample hs => hs.1)
  have hallMean := (Finset.eventually_all (Finset.range time)).mpr
    (fun j hj => hmeanNonneg j (Finset.mem_range.mp hj))
  have hmeanZero : (fun sample => ∑ j ∈ Finset.range time,
      (prob[increment j | filtration j]) sample) =ᵐ[prob] 0 := by
    filter_upwards [hbudget, hallMean] with sample hs hm
    exact le_antisymm hs (Finset.sum_nonneg fun j hj => hm j hj)
  have hsumInt : Integrable (fun sample => ∑ j ∈ Finset.range time, increment j sample) prob :=
    integrable_finset_sum _ (fun j hj => hint j (Finset.mem_range.mp hj))
  have hallIncrement := (Finset.eventually_all (Finset.range time)).mpr
    (fun j hj => hbound j (Finset.mem_range.mp hj))
  have hsumNonneg : 0 ≤ᵐ[prob] (fun sample => ∑ j ∈ Finset.range time, increment j sample) := by
    filter_upwards [hallIncrement] with sample hx
    exact Finset.sum_nonneg fun j hj => (hx j hj).1
  have hsumIntegral : (∫ sample, ∑ j ∈ Finset.range time, increment j sample ∂prob) = 0 := by
    calc
      _ = ∑ j ∈ Finset.range time, ∫ sample, increment j sample ∂prob :=
        integral_finset_sum _ (fun j hj => hint j (Finset.mem_range.mp hj))
      _ = ∑ j ∈ Finset.range time,
          ∫ sample, (prob[increment j | filtration j]) sample ∂prob := by
        apply Finset.sum_congr rfl
        intro j hj
        exact (integral_condExp (filtration.le j)).symm
      _ = ∫ sample, ∑ j ∈ Finset.range time,
          (prob[increment j | filtration j]) sample ∂prob :=
        (integral_finset_sum _ (fun j hj => integrable_condExp)).symm
      _ = 0 := by rw [integral_congr_ae hmeanZero]; simp
  exact ⟨(integral_eq_zero_iff_of_nonneg_ae hsumNonneg hsumInt).mp hsumIntegral, hmeanZero⟩

theorem centered_positive_deviation_zero_of_zero_budget {Sample : Type*}
    {full : MeasurableSpace Sample} (prob : Measure Sample) [IsProbabilityMeasure prob]
    (filtration : Filtration ℕ full) (increment : ℕ → Sample → ℝ)
    {b deviation : ℝ} (time : ℕ)
    (hadapted : ∀ j < time, Measurable[filtration (j + 1)] (increment j))
    (hbound : ∀ j < time, ∀ᵐ sample ∂prob, increment j sample ∈ Set.Icc (0 : ℝ) b)
    (hbudget : ∀ᵐ sample ∂prob,
      (∑ j ∈ Finset.range time, (prob[increment j | filtration j]) sample) ≤ 0)
    (hdeviation : 0 < deviation) :
    prob.real {sample | deviation ≤ ∑ j ∈ Finset.range time,
      (increment j sample - (prob[increment j | filtration j]) sample)} = 0 := by
  obtain ⟨hx, hm⟩ := sums_zero_of_zero_meanBudget prob filtration increment time hadapted hbound hbudget
  have hevent : {sample | deviation ≤ ∑ j ∈ Finset.range time,
      (increment j sample - (prob[increment j | filtration j]) sample)} =ᵐ[prob]
      (∅ : Set Sample) := by
    filter_upwards [hx, hm] with sample hxs hms
    simp only [Pi.zero_apply] at hxs hms
    apply propext
    change (deviation ≤ ∑ j ∈ Finset.range time,
      (increment j sample - (prob[increment j | filtration j]) sample)) ↔ False
    rw [Finset.sum_sub_distrib, hxs, hms]
    simp [not_le.mpr hdeviation]
  rw [measureReal_congr hevent, measureReal_empty]

/-- A zero increment bound forces the centered sum to vanish almost surely. -/
theorem centered_positive_deviation_zero_of_zero_bound {Sample : Type*}
    {full : MeasurableSpace Sample} (prob : Measure Sample) [IsProbabilityMeasure prob]
    (filtration : Filtration ℕ full) (increment : ℕ → Sample → ℝ)
    {deviation : ℝ} (time : ℕ)
    (hadapted : ∀ j < time, Measurable[filtration (j + 1)] (increment j))
    (hbound : ∀ j < time, ∀ᵐ sample ∂prob, increment j sample ∈ Set.Icc (0 : ℝ) 0)
    (hdeviation : 0 < deviation) :
    prob.real {sample | deviation ≤ ∑ j ∈ Finset.range time,
      (increment j sample - (prob[increment j | filtration j]) sample)} = 0 := by
  have hmeanZero : ∀ j < time, prob[increment j | filtration j] =ᵐ[prob] 0 := by
    intro j hj
    have hx : increment j =ᵐ[prob] 0 := (hbound j hj).mono fun sample hs => le_antisymm hs.2 hs.1
    exact (condExp_congr_ae hx).trans (Filter.EventuallyEq.of_eq condExp_zero)
  have hall := (Finset.eventually_all (Finset.range time)).mpr
    (fun j hj => hmeanZero j (Finset.mem_range.mp hj))
  apply centered_positive_deviation_zero_of_zero_budget prob filtration increment time
    hadapted hbound ?_ hdeviation
  filter_upwards [hall] with sample hs
  simp only [Finset.sum_eq_zero (fun j hj => hs j hj), le_refl]

/-- The finite-horizon predictable-mean Bernstein estimate, including zero
increment bound and zero mean budget as separately proved degenerate cases. -/
theorem predictable_mean_bernstein {Sample : Type*} {full : MeasurableSpace Sample}
    (prob : Measure Sample) [IsProbabilityMeasure prob] (filtration : Filtration ℕ full)
    (increment : ℕ → Sample → ℝ) {b meanBudget deviation : ℝ} (time : ℕ)
    (hadapted : ∀ j < time, Measurable[filtration (j + 1)] (increment j))
    (hbound : ∀ j < time, ∀ᵐ sample ∂prob, increment j sample ∈ Set.Icc (0 : ℝ) b)
    (hbudget : ∀ᵐ sample ∂prob,
      (∑ j ∈ Finset.range time, (prob[increment j | filtration j]) sample) ≤ meanBudget)
    (hb : 0 ≤ b) (hmeanBudget : 0 ≤ meanBudget) (hdeviation : 0 < deviation) :
    prob.real {sample | deviation ≤ ∑ j ∈ Finset.range time,
      (increment j sample - (prob[increment j | filtration j]) sample)} ≤
      Real.exp (-deviation ^ 2 / (2 * (b * meanBudget + b * deviation / 3))) := by
  rcases eq_or_lt_of_le hb with hbzero | hbpos
  · subst b
    rw [centered_positive_deviation_zero_of_zero_bound prob filtration increment time
      hadapted hbound hdeviation]
    exact (Real.exp_pos _).le
  · rcases eq_or_lt_of_le hmeanBudget with hmzero | hmpos
    · subst meanBudget
      rw [centered_positive_deviation_zero_of_zero_budget prob filtration increment time
        hadapted hbound hbudget hdeviation]
      exact (Real.exp_pos _).le
    · exact predictable_mean_bernstein_finite_pos prob filtration increment time
        hadapted hbound hbudget hbpos hmpos hdeviation

/-- The uncentered form stated in Lemma 8.2 of the paper. This bound uses a
non-strict event, and therefore also bounds the paper's strict upper-tail event. -/
theorem predictable_mean_budget_upper_tail {Sample : Type*} {full : MeasurableSpace Sample}
    (prob : Measure Sample) [IsProbabilityMeasure prob] (filtration : Filtration ℕ full)
    (increment : ℕ → Sample → ℝ) {b meanBudget deviation : ℝ} (time : ℕ)
    (hadapted : ∀ j < time, Measurable[filtration (j + 1)] (increment j))
    (hbound : ∀ j < time, ∀ᵐ sample ∂prob, increment j sample ∈ Set.Icc (0 : ℝ) b)
    (hbudget : ∀ᵐ sample ∂prob,
      (∑ j ∈ Finset.range time, (prob[increment j | filtration j]) sample) ≤ meanBudget)
    (hb : 0 ≤ b) (hmeanBudget : 0 ≤ meanBudget) (hdeviation : 0 < deviation) :
    prob.real {sample | meanBudget + deviation ≤
      ∑ j ∈ Finset.range time, increment j sample} ≤
      Real.exp (-deviation ^ 2 / (2 * (b * meanBudget + b * deviation / 3))) := by
  have h := predictable_mean_bernstein prob filtration increment time hadapted hbound hbudget
    hb hmeanBudget hdeviation
  refine le_trans (ENNReal.toReal_mono (by finiteness) (measure_mono_ae ?_)) h
  filter_upwards [hbudget] with sample hs
  intro hsum
  change meanBudget + deviation ≤ ∑ j ∈ Finset.range time, increment j sample at hsum
  change deviation ≤ ∑ j ∈ Finset.range time,
    (increment j sample - (prob[increment j | filtration j]) sample)
  rw [Finset.sum_sub_distrib]
  linarith

end TailPacking.MartingaleBounds
