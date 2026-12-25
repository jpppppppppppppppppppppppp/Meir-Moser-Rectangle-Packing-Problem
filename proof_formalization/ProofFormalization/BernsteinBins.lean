import ProofFormalization.MartingaleBounds
import ProofFormalization.Concentration
import ProofFormalization.BinWindows

/-!
# Bernstein occupancy bounds for the actual randomized quotas

Independence is used to prove, rather than assume, the predictable conditional
means. The martingale Bernstein theorem is then applied to the bounded quotas.
-/

namespace TailPacking.BernsteinBins

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory NNReal

noncomputable section

def independentPast {Sample : Type*} [full : MeasurableSpace Sample] {count : ℕ}
    (value : Fin count → Sample → ℝ) (hmeas : ∀ job, Measurable (value job)) :
    Filtration ℕ full where
  seq time := ⨆ (job : Fin count) (_ : job.val < time),
    MeasurableSpace.comap (value job) (inferInstance : MeasurableSpace ℝ)
  mono' := by
    intro earlier later htime
    apply iSup_le
    intro job
    apply iSup_le
    intro hjob
    exact le_iSup_of_le job (le_iSup_of_le (lt_of_lt_of_le hjob htime) le_rfl)
  le' _ := iSup_le fun job => iSup_le fun _ => (hmeas job).comap_le

def paddedValue {Sample : Type*} {count : ℕ} (value : Fin count → Sample → ℝ)
    (time : ℕ) : Sample → ℝ :=
  if htime : time < count then value ⟨time, htime⟩ else 0

theorem paddedValue_eq {Sample : Type*} {count : ℕ} (value : Fin count → Sample → ℝ)
    (job : Fin count) : paddedValue value job.val = value job := by
  simp [paddedValue, job.isLt]

theorem paddedValue_adapted {Sample : Type*} [MeasurableSpace Sample] {count : ℕ}
    (value : Fin count → Sample → ℝ) (hmeas : ∀ job, Measurable (value job))
    (time : ℕ) (htime : time < count) :
    Measurable[independentPast value hmeas (time + 1)] (paddedValue value time) := by
  rw [show paddedValue value time = value ⟨time, htime⟩ by simp [paddedValue, htime]]
  apply (comap_measurable (value ⟨time, htime⟩)).mono _ le_rfl
  exact le_iSup_of_le ⟨time, htime⟩ (le_iSup_of_le (Nat.lt_succ_self time) le_rfl)

/-- A finite independent variable has its unconditional mean even after all
earlier variables are revealed. The statement concerns Mathlib's `condExp`. -/
theorem independent_condMean {Sample : Type*} [MeasurableSpace Sample]
    (prob : Measure Sample) [IsProbabilityMeasure prob] {count : ℕ}
    (value : Fin count → Sample → ℝ) (hmeas : ∀ job, Measurable (value job))
    (hindep : iIndepFun value prob) (job : Fin count) :
    prob[paddedValue value job.val | independentPast value hmeas job.val] =ᵐ[prob]
      fun _ => ∫ sample, value job sample ∂prob := by
  rw [paddedValue_eq]
  have hdisjoint : Disjoint ({job} : Set (Fin count)) {earlier | earlier.val < job.val} := by
    simp
  have hi := indep_iSup_of_disjoint (fun index => (hmeas index).comap_le) hindep hdisjoint
  rw [iSup_singleton] at hi
  exact condExp_indep_eq (hmeas job).comap_le ((independentPast value hmeas).le job.val)
    (comap_measurable (value job)).stronglyMeasurable hi

theorem paddedValue_sum {Sample : Type*} {count : ℕ} (value : Fin count → Sample → ℝ)
    (sample : Sample) :
    (∑ time ∈ Finset.range count, paddedValue value time sample) = ∑ job, value job sample := by
  rw [← Fin.sum_univ_eq_sum_range (fun time => paddedValue value time sample)]
  simp only [paddedValue_eq]

/-- Finite independent nonnegative variables satisfy the predictable-budget
Bernstein estimate because their conditional means were derived above. -/
theorem independent_bernstein {Sample : Type*} [MeasurableSpace Sample]
    (prob : Measure Sample) [IsProbabilityMeasure prob] {count : ℕ}
    (value : Fin count → Sample → ℝ) (hmeas : ∀ job, Measurable (value job))
    (hindep : iIndepFun value prob) {bound meanBudget deviation : ℝ}
    (hvalue : ∀ job, ∀ᵐ sample ∂prob, value job sample ∈ Set.Icc (0 : ℝ) bound)
    (hmean : (∑ job, ∫ sample, value job sample ∂prob) ≤ meanBudget)
    (hbound : 0 ≤ bound) (hmeanBudget : 0 ≤ meanBudget) (hdeviation : 0 < deviation) :
    prob.real {sample | meanBudget + deviation ≤ ∑ job, value job sample} ≤
      Real.exp (-deviation ^ 2 / (2 * (bound * meanBudget + bound * deviation / 3))) := by
  have hconditional := ae_all_iff.mpr (independent_condMean prob value hmeas hindep)
  have hbudget : ∀ᵐ sample ∂prob,
      (∑ time ∈ Finset.range count,
        prob[paddedValue value time | independentPast value hmeas time] sample) ≤ meanBudget := by
    filter_upwards [hconditional] with sample hs
    rw [← Fin.sum_univ_eq_sum_range
      (fun time => prob[paddedValue value time | independentPast value hmeas time] sample)]
    simpa only [hs] using hmean
  have htail := MartingaleBounds.predictable_mean_budget_upper_tail prob (independentPast value hmeas)
    (paddedValue value) count (paddedValue_adapted value hmeas)
    (fun time htime => by simpa [paddedValue, htime] using hvalue ⟨time, htime⟩)
    hbudget hbound hmeanBudget hdeviation
  simpa only [paddedValue_sum] using htail

theorem uniformMarks_quota_bernstein (count : ℕ) (left right : Fin count → ℝ)
    {bound meanBudget deviation : ℝ}
    (hquota : ∀ job shift, Concentration.binQuota (left job) (right job) shift ∈
      Set.Icc (0 : ℝ) bound)
    (hmean : (∑ job, (right job - left job)) ≤ meanBudget)
    (hbound : 0 ≤ bound) (hmeanBudget : 0 ≤ meanBudget) (hdeviation : 0 < deviation) :
    (Concentration.uniformMarks count).real {sample |
      meanBudget + deviation ≤ ∑ job,
        Concentration.binQuota (left job) (right job) (sample job)} ≤
      Real.exp (-deviation ^ 2 / (2 * (bound * meanBudget + bound * deviation / 3))) := by
  letI := Quotas.unitInterval_probability
  letI := Concentration.uniformMarks_probability count
  let value := fun job (sample : Fin count → ℝ) =>
    Concentration.binQuota (left job) (right job) (sample job)
  have hmeas : ∀ job, Measurable (value job) := fun job =>
    (Concentration.measurable_binQuota (left job) (right job)).comp (measurable_pi_apply job)
  have hindep : iIndepFun value (Concentration.uniformMarks count) :=
    iIndepFun_pi (μ := fun _ : Fin count => volume.restrict (Set.Ico (0 : ℝ) 1))
      (X := fun job => Concentration.binQuota (left job) (right job))
      (fun job => (Concentration.measurable_binQuota (left job) (right job)).aemeasurable)
  have hmeans : ∀ job, (∫ sample, value job sample ∂Concentration.uniformMarks count) =
      right job - left job := by
    intro job
    apply Concentration.uniform_binQuota_mean
    refine ⟨(measurable_pi_apply job).aemeasurable, measurable_id.aemeasurable, ?_⟩
    rw [Measure.map_id]
    exact (measurePreserving_eval
      (fun _ : Fin count => volume.restrict (Set.Ico (0 : ℝ) 1)) job).map_eq
  exact independent_bernstein (Concentration.uniformMarks count) value hmeas hindep
    (fun job => ae_of_all _ (fun sample => hquota job (sample job)))
    (by simpa only [hmeans] using hmean) hbound hmeanBudget hdeviation

theorem quotaAtLengths_eq_binQuota (demand length total before : ℕ) (shift : ℝ) :
    (Bins.quotaAtLengths demand length total before shift : ℝ) =
      Concentration.binQuota ((demand : ℝ) * (before : ℝ) / total)
        ((demand : ℝ) * ((before + length : ℕ) : ℝ) / total) shift := rfl

theorem quotaAtLengths_nonneg (demand length total before : ℕ) (shift : ℝ) :
    0 ≤ (Bins.quotaAtLengths demand length total before shift : ℝ) := by
  rw [quotaAtLengths_eq_binQuota]
  apply Concentration.binQuota_nonneg
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg total)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg demand)
  exact_mod_cast Nat.le_add_right before length

/-- The floor quotas with the actual retained-length denominators obey a
Bernstein capacity bound. Empty job families are permitted. -/
theorem uniform_lengthQuotas_capacity (count : ℕ) (demand total before : Fin count → ℕ)
    (length : ℕ) {bound rho rhoBin : ℝ}
    (hquota : ∀ job shift,
      (Bins.quotaAtLengths (demand job) length (total job) (before job) shift : ℝ) ≤ bound)
    (hload : (∑ job, (demand job : ℝ) / (total job : ℝ)) ≤ rho)
    (hbound : 0 ≤ bound) (hrho : 0 ≤ rho) (hgap : rho < rhoBin) (hlength : 0 < length) :
    (Concentration.uniformMarks count).real {sample |
      rhoBin * length ≤ ∑ job,
        (Bins.quotaAtLengths (demand job) length (total job) (before job) (sample job) : ℝ)} ≤
      Real.exp (-((rhoBin - rho) ^ 2 * length) /
        (2 * bound * (rho + (rhoBin - rho) / 3))) := by
  let left := fun job => (demand job : ℝ) * (before job : ℝ) / total job
  let right := fun job => (demand job : ℝ) * ((before job + length : ℕ) : ℝ) / total job
  have hlengthReal : (0 : ℝ) < length := by exact_mod_cast hlength
  have hmean : (∑ job, (right job - left job)) ≤ rho * length := by
    have heach (job : Fin count) : right job - left job =
        ((demand job : ℝ) / total job) * length := by
      dsimp [right, left]
      push_cast
      ring
    simp_rw [heach]
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hload hlengthReal.le
  have htail := uniformMarks_quota_bernstein count left right
    (bound := bound) (meanBudget := rho * length) (deviation := (rhoBin - rho) * length)
    (fun job shift => ⟨quotaAtLengths_nonneg _ _ _ _ _, hquota job shift⟩)
    hmean hbound (mul_nonneg hrho hlengthReal.le) (mul_pos (sub_pos.mpr hgap) hlengthReal)
  have hthreshold : rho * length + (rhoBin - rho) * length = rhoBin * length := by ring
  rw [hthreshold] at htail
  have hdenom : 2 * (bound * (rho * length) + bound * ((rhoBin - rho) * length) / 3) =
      (2 * bound * (rho + (rhoBin - rho) / 3)) * length := by ring
  have hnumer : -((rhoBin - rho) * length) ^ 2 =
      (-((rhoBin - rho) ^ 2 * length)) * length := by ring
  rw [hdenom, hnumer, mul_div_mul_right _ _ hlengthReal.ne'] at htail
  exact htail

/-- The exponent `11/20` comes from bin length `s^(13/20)` divided by the
single-job quota bound `s^(1/10)`. No bound on the number of jobs is needed. -/
theorem uniform_lengthQuotas_scaled_capacity (count : ℕ)
    (demand total before : Fin count → ℕ) (length : ℕ)
    {scale constant rho rhoBin : ℝ} (hscale : 0 < scale) (hconstant : 0 < constant)
    (hrho : 0 ≤ rho) (hgap : rho < rhoBin)
    (hlength : (1 / 2 : ℝ) * scale ^ (13 / 20 : ℝ) ≤ (length : ℝ))
    (hquota : ∀ job shift,
      (Bins.quotaAtLengths (demand job) length (total job) (before job) shift : ℝ) ≤
        constant * scale ^ (1 / 10 : ℝ))
    (hload : (∑ job, (demand job : ℝ) / (total job : ℝ)) ≤ rho) :
    (Concentration.uniformMarks count).real {sample |
      rhoBin * length ≤ ∑ job,
        (Bins.quotaAtLengths (demand job) length (total job) (before job) (sample job) : ℝ)} ≤
      Real.exp (-((rhoBin - rho) ^ 2 / (4 * constant * (rho + (rhoBin - rho) / 3))) *
        scale ^ (11 / 20 : ℝ)) := by
  have hlengthReal : (0 : ℝ) < length :=
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (Real.rpow_pos_of_pos hscale _)).trans_le hlength
  have htail := uniform_lengthQuotas_capacity count demand total before length hquota hload
    (mul_nonneg hconstant.le (Real.rpow_nonneg hscale.le _)) hrho hgap
    (by exact_mod_cast hlengthReal)
  apply htail.trans
  apply Real.exp_le_exp.mpr
  have hfactor : 0 < rho + (rhoBin - rho) / 3 := by linarith
  have hpow : scale ^ (11 / 20 : ℝ) * scale ^ (1 / 10 : ℝ) =
      scale ^ (13 / 20 : ℝ) := by
    rw [← Real.rpow_add hscale]
    norm_num
  have hlength' : scale ^ (11 / 20 : ℝ) * scale ^ (1 / 10 : ℝ) ≤ 2 * length := by
    rw [hpow]
    linarith
  have hexponent : -((rhoBin - rho) ^ 2 * length) /
      (2 * (constant * scale ^ (1 / 10 : ℝ)) * (rho + (rhoBin - rho) / 3)) ≤
      -((rhoBin - rho) ^ 2 * scale ^ (11 / 20 : ℝ)) /
        (4 * constant * (rho + (rhoBin - rho) / 3)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hmul := mul_le_mul_of_nonneg_left hlength'
      (show 0 ≤ 2 * constant * (rho + (rhoBin - rho) / 3) * (rhoBin - rho) ^ 2 by positivity)
    nlinarith
  convert hexponent using 1; ring

theorem binLength_lower (start : ℕ) (hstart : 16 ≤ start) :
    (1 / 2 : ℝ) * (start : ℝ) ^ (13 / 20 : ℝ) ≤ (Bins.binLength start : ℝ) := by
  have hstartReal : (2 : ℝ) ^ 4 ≤ start := by exact_mod_cast hstart
  have hroot : (2 : ℝ) ≤ (start : ℝ) ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow (show (0 : ℝ) ≤ 2 ^ 4 by norm_num) hstartReal
      (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    simpa only [Windows.fourth_root_fourth_power (show (0 : ℝ) ≤ 2 by norm_num)] using h
  have hlarge : (2 : ℝ) ≤ (start : ℝ) ^ (13 / 20 : ℝ) := hroot.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) (by norm_num))
  have hfloor := Nat.lt_floor_add_one ((start : ℝ) ^ (13 / 20 : ℝ))
  unfold Bins.binLength
  linarith

/-- Deleting the two boundary portions increases each original fractional
load by at most `100/99` once the common starting scale is large enough. -/
theorem eventually_retained_fractional_load :
    ∃ scaleThreshold : ℝ, ∀ scale : ℝ, scaleThreshold ≤ scale →
      ∀ initial : ℕ, 1 ≤ initial → (initial : ℝ) ≤ scale → ∀ demand : ℕ,
        (demand : ℝ) / (Bins.retainedWindow initial (1 / scale)).card ≤
          (100 / 99 : ℝ) *
            ((demand : ℝ) / (Windows.admissible (1 / scale)).ncard) := by
  have hlimit : Filter.Tendsto (fun scale : ℝ => 120 * scale ^ (-(1 / 10 : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using Filter.Tendsto.const_mul 120
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 10 by norm_num))
  obtain ⟨threshold, hthreshold⟩ := Filter.eventually_atTop.mp
    (hlimit.eventually_lt_const (show (0 : ℝ) < 1 / 100 by norm_num))
  refine ⟨max ((100 : ℝ) ^ 4) threshold, ?_⟩
  intro scale hscale initial hinitial his demand
  have hs100 := (le_max_left ((100 : ℝ) ^ 4) threshold).trans hscale
  have hsmall := hthreshold scale ((le_max_right ((100 : ℝ) ^ 4) threshold).trans hscale)
  have hspos : 0 < scale := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 100 ^ 4) hs100
  have hcard := (Bins.window_card_comparable scale hs100).1
  have hcardPos : (0 : ℝ) < (Windows.admissible (1 / scale)).ncard :=
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 20) (Real.rpow_pos_of_pos hspos _)).trans_le hcard
  have hrelative := (Bins.retainedWindow_relative_loss scale hs100 initial hinitial his).2
  have hratio : (99 / 100 : ℝ) ≤
      ((Bins.retainedWindow initial (1 / scale)).card : ℝ) /
        (Windows.admissible (1 / scale)).ncard := by linarith
  have hdenom := (le_div_iff₀ hcardPos).mp hratio
  have hretPos : (0 : ℝ) < (Bins.retainedWindow initial (1 / scale)).card :=
    (mul_pos (by norm_num : (0 : ℝ) < 99 / 100) hcardPos).trans_le hdenom
  calc
    _ ≤ ((100 / 99 : ℝ) * demand) / (Windows.admissible (1 / scale)).ncard := by
      apply (div_le_div_iff₀ hretPos hcardPos).mpr
      have hmul := mul_le_mul_of_nonneg_left hdenom (Nat.cast_nonneg demand)
      nlinarith
    _ = _ := by ring

def rowJobDemand (scale width reserve : ℝ) : ℕ :=
  Geometry.rowDemand width reserve (Windows.largestAdmissibleWidth (1 / scale))

/-- Lemma 4.2 for the actual complete bins, actual row demand and original
total input-load budget `0.86`. The mark space is the genuine independent uniform
product. All constants are uniform in the finite job pool and the bin index. -/
theorem eventually_actual_bin_capacity (widthConstant : ℝ) (hwidthConstant : 0 ≤ widthConstant) :
    ∃ initialThreshold : ℕ, ∀ initial : ℕ, initialThreshold ≤ initial →
      ∀ bin count : ℕ, ∀ scale width reserve : Fin count → ℝ, ∀ before : Fin count → ℕ,
      (∀ job, (initial : ℝ) ≤ scale job) →
      (∀ job, 0 ≤ reserve job) → (∀ job, reserve job ≤ width job) →
      (∀ job, width job ≤ widthConstant * (1 / scale job) ^ (4 / 5 : ℝ)) →
      (∀ job, bin ∈ Bins.completeBins initial (1 / scale job)) →
      (∑ job, (rowJobDemand (scale job) (width job) (reserve job) : ℝ) /
        (Windows.admissible (1 / scale job)).ncard) ≤ (43 / 50 : ℝ) →
      (Concentration.uniformMarks count).real {sample |
        (9 / 10 : ℝ) * Bins.binLength (Bins.binStart initial bin) ≤
          ∑ job, (Bins.quotaAtLengths (rowJobDemand (scale job) (width job) (reserve job))
            (Bins.binLength (Bins.binStart initial bin))
            (Bins.retainedWindow initial (1 / scale job)).card (before job) (sample job) : ℝ)} ≤
        Real.exp (-((1 / 40 : ℝ) ^ 2 / (4 * (160 * widthConstant + 1) * (53 / 60 : ℝ))) *
          (Bins.binStart initial bin : ℝ) ^ (11 / 20 : ℝ)) := by
  obtain ⟨quotaThreshold, hquotaThreshold⟩ := Bins.eventually_job_quota_bound
  obtain ⟨loadThreshold, hloadThreshold⟩ := eventually_retained_fractional_load
  let threshold := max ((100 : ℝ) ^ 4) (max quotaThreshold loadThreshold)
  refine ⟨max 16 ⌈threshold⌉₊, ?_⟩
  intro initial hinitial bin count scale width reserve before hscale hreserve hreserveWidth
    hwidth hcomplete hload
  have hinitial16 : 16 ≤ initial := (le_max_left 16 ⌈threshold⌉₊).trans hinitial
  have hinitialOne : 1 ≤ initial := by omega
  have hthreshold : threshold ≤ (initial : ℝ) :=
    (Nat.le_ceil threshold).trans (by exact_mod_cast (le_max_right 16 ⌈threshold⌉₊).trans hinitial)
  have hs100 (job : Fin count) : (100 : ℝ) ^ 4 ≤ scale job :=
    (le_max_left _ _).trans (hthreshold.trans (hscale job))
  have hsQuota (job : Fin count) : quotaThreshold ≤ scale job :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans (hthreshold.trans (hscale job))
  have hsLoad (job : Fin count) : loadThreshold ≤ scale job :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans (hthreshold.trans (hscale job))
  have hstart : initial ≤ Bins.binStart initial bin := by
    have h := Bins.binStart_lower initial hinitialOne bin
    omega
  have hstartPos : (0 : ℝ) < Bins.binStart initial bin := by exact_mod_cast (by omega : 0 < Bins.binStart initial bin)
  have hconstant : 0 < 160 * widthConstant + 1 := by positivity
  have hquota : ∀ job shift,
      (Bins.quotaAtLengths (rowJobDemand (scale job) (width job) (reserve job))
        (Bins.binLength (Bins.binStart initial bin))
        (Bins.retainedWindow initial (1 / scale job)).card (before job) shift : ℝ) ≤
          (160 * widthConstant + 1) * (Bins.binStart initial bin : ℝ) ^ (1 / 10 : ℝ) := by
    intro job shift
    have h := hquotaThreshold (scale job) (hsQuota job) initial hinitialOne (hscale job)
      (width job) (reserve job) widthConstant hwidthConstant (hreserve job) (hreserveWidth job)
      (hwidth job) bin (hcomplete job) (before job) shift
    have hs40 : (40 : ℝ) ^ 4 ≤ scale job :=
      (show (40 : ℝ) ^ 4 ≤ 100 ^ 4 by norm_num).trans (hs100 job)
    have hwindow := Windows.uniform_window_estimates_reciprocal (scale job) hs40
    have hstartWindow := Bins.complete_bin_start_in_window initial hinitialOne (1 / scale job)
      hwindow.nonempty hwindow.finite bin (hcomplete job)
    have hscaleStart := (Bins.window_indices_comparable (scale job) hs40 _ hstartWindow).1
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ hconstant.le
    exact Real.rpow_le_rpow (by linarith [hs40]) hscaleStart (by norm_num)
  have hretainedLoad :
      (∑ job, (rowJobDemand (scale job) (width job) (reserve job) : ℝ) /
        (Bins.retainedWindow initial (1 / scale job)).card) ≤ (7 / 8 : ℝ) := by
    have hper := Finset.sum_le_sum (fun job (_ : job ∈ (Finset.univ : Finset (Fin count))) =>
      hloadThreshold (scale job) (hsLoad job) initial hinitialOne (hscale job)
        (rowJobDemand (scale job) (width job) (reserve job)))
    rw [← Finset.mul_sum] at hper
    have hscaled := mul_le_mul_of_nonneg_left hload (show (0 : ℝ) ≤ 100 / 99 by norm_num)
    linarith
  have htail := uniform_lengthQuotas_scaled_capacity count
    (fun job => rowJobDemand (scale job) (width job) (reserve job))
    (fun job => (Bins.retainedWindow initial (1 / scale job)).card) before
    (Bins.binLength (Bins.binStart initial bin)) hstartPos hconstant
    (show (0 : ℝ) ≤ 7 / 8 by norm_num) (show (7 / 8 : ℝ) < 9 / 10 by norm_num)
    (binLength_lower _ (hinitial16.trans hstart)) hquota hretainedLoad
  convert htail using 1; norm_num

theorem actual_bin_capacity_rate_pos (widthConstant : ℝ) (hwidthConstant : 0 ≤ widthConstant) :
    0 < (1 / 40 : ℝ) ^ 2 / (4 * (160 * widthConstant + 1) * (53 / 60 : ℝ)) := by positivity

/-- A polynomial number of failures can be absorbed by halving a positive
stretched-exponential rate. This analytic fact does not assert any event bound. -/
theorem eventually_polynomial_absorbed (factor power exponent rate : ℝ)
    (hexponent : 0 < exponent) (hrate : 0 < rate) :
    ∀ᶠ scale : ℝ in Filter.atTop,
      factor * scale ^ power * Real.exp (-rate * scale ^ exponent) ≤
        Real.exp (-(rate / 2) * scale ^ exponent) := by
  have hscale := tendsto_rpow_atTop hexponent
  have hbase := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (power / exponent)
    (rate / 2) (by positivity)).comp hscale
  have hlimit : Filter.Tendsto
      (fun scale : ℝ => factor * scale ^ power * Real.exp (-(rate / 2) * scale ^ exponent))
      Filter.atTop (nhds 0) := by
    have hmul := hbase.const_mul factor
    simp only [mul_zero] at hmul
    apply hmul.congr'
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with scale hpositive
    simp only [Function.comp_apply]
    rw [← Real.rpow_mul hpositive.le,
      show exponent * (power / exponent) = power by field_simp]
    ring
  filter_upwards [hlimit.eventually_lt_const zero_lt_one] with scale hsmall
  calc
    _ = (factor * scale ^ power * Real.exp (-(rate / 2) * scale ^ exponent)) *
        Real.exp (-(rate / 2) * scale ^ exponent) := by
      rw [mul_assoc (factor * scale ^ power), ← Real.exp_add]
      congr 2
      ring
    _ ≤ 1 * Real.exp (-(rate / 2) * scale ^ exponent) :=
      mul_le_mul_of_nonneg_right hsmall.le (Real.exp_pos _).le
    _ = _ := one_mul _

/-- Finite union bound with a polynomial index count. Its event-bound inputs
must be supplied by the individual capacity theorem; independence is unnecessary. -/
theorem eventually_polynomial_union_bound {Sample Index : Type*} [MeasurableSpace Sample]
    (prob : Measure Sample) [IsProbabilityMeasure prob]
    (factor power exponent rate : ℝ) (hexponent : 0 < exponent) (hrate : 0 < rate) :
    ∃ scaleThreshold : ℝ, ∀ scale : ℝ, scaleThreshold ≤ scale →
      ∀ indices : Finset Index, ∀ bad : Index → Set Sample,
      (indices.card : ℝ) ≤ factor * scale ^ power →
      (∀ index ∈ indices, prob.real (bad index) ≤ Real.exp (-rate * scale ^ exponent)) →
      prob.real (⋃ index ∈ indices, bad index) ≤ Real.exp (-(rate / 2) * scale ^ exponent) := by
  obtain ⟨threshold, hthreshold⟩ := Filter.eventually_atTop.mp
    (eventually_polynomial_absorbed factor power exponent rate hexponent hrate)
  refine ⟨threshold, ?_⟩
  intro scale hscale indices bad hcount hbad
  calc
    _ ≤ ∑ index ∈ indices, prob.real (bad index) := measureReal_biUnion_finset_le indices bad
    _ ≤ ∑ _ ∈ indices, Real.exp (-rate * scale ^ exponent) := Finset.sum_le_sum hbad
    _ = (indices.card : ℝ) * Real.exp (-rate * scale ^ exponent) := by simp
    _ ≤ factor * scale ^ power * Real.exp (-rate * scale ^ exponent) :=
      mul_le_mul_of_nonneg_right hcount (Real.exp_pos _).le
    _ ≤ _ := hthreshold scale hscale

theorem source_to_target_exponent {target : ℝ} (htarget : 0 ≤ target) :
    (target ^ (4 / 5 : ℝ)) ^ (11 / 20 : ℝ) = target ^ (11 / 25 : ℝ) := by
  rw [← Real.rpow_mul htarget]
  norm_num

/-- The source-bin exponent becomes `11/25` in the target scale `N`. A
polynomial number of bins is absorbed, with no independence between bin failures. -/
theorem eventually_source_bin_union_bound {Sample Index : Type*} [MeasurableSpace Sample]
    (prob : Measure Sample) [IsProbabilityMeasure prob] (factor rate : ℝ) (hrate : 0 < rate) :
    ∃ targetThreshold : ℝ, ∀ target : ℝ, targetThreshold ≤ target →
      ∀ indices : Finset Index, ∀ bad : Index → Set Sample,
      (indices.card : ℝ) ≤ factor * target ^ (7 / 25 : ℝ) →
      (∀ index ∈ indices,
        prob.real (bad index) ≤ Real.exp (-rate * (target ^ (4 / 5 : ℝ)) ^ (11 / 20 : ℝ))) →
      prob.real (⋃ index ∈ indices, bad index) ≤
        Real.exp (-(rate / 2) * target ^ (11 / 25 : ℝ)) := by
  obtain ⟨threshold, hthreshold⟩ := eventually_polynomial_union_bound (Index := Index)
    prob factor (7 / 25) (11 / 25) rate (by norm_num) hrate
  refine ⟨max 0 threshold, ?_⟩
  intro target htarget indices bad hcount hbad
  have htzero := (le_max_left 0 threshold).trans htarget
  apply hthreshold target ((le_max_right 0 threshold).trans htarget) indices bad hcount
  simpa only [source_to_target_exponent htzero] using hbad

end

end TailPacking.BernsteinBins
