import ProofFormalization.Quotas

/-!
# Independent-variable concentration for a fixed bin

This file follows the Hoeffding moment-generating-function argument in Section 8
of the paper and applies it to the exact floor quotas of Section 4. It does not
formalize the paper's martingale Bernstein inequality or its adaptive input pool.
-/

namespace TailPacking.Concentration

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- A single job's integer quota in a specified bin, viewed as a real random
variable for integration. `left` and `right` are normalized cumulative lengths. -/
noncomputable def binQuota (left right shift : ℝ) : ℝ :=
  ((⌊right + shift⌋ - ⌊left + shift⌋ : ℤ) : ℝ)

theorem measurable_binQuota (left right : ℝ) : Measurable (binQuota left right) := by
  unfold binQuota
  fun_prop

/-- The possible values of one floor quota lie in an interval of length one.
This holds for every real shift, not only almost everywhere on `[0,1)`. -/
theorem binQuota_mem_Icc (left right shift : ℝ) :
    binQuota left right shift ∈ Set.Icc (⌊right - left⌋ : ℝ)
      ((⌊right - left⌋ : ℝ) + 1) := by
  have hsum : right - left + (left + shift) = right + shift := by ring
  have hlo := Int.le_floor_add (right - left) (left + shift)
  have hhi := Int.le_floor_add_floor (right - left) (left + shift)
  rw [hsum] at hlo hhi
  constructor
  · have h : ⌊right - left⌋ ≤ ⌊right + shift⌋ - ⌊left + shift⌋ := by omega
    unfold binQuota
    exact_mod_cast h
  · have h : ⌊right + shift⌋ - ⌊left + shift⌋ ≤ ⌊right - left⌋ + 1 := by omega
    unfold binQuota
    exact_mod_cast h

theorem binQuota_nonneg {left right : ℝ} (h : left ≤ right) (shift : ℝ) :
    0 ≤ binQuota left right shift := by
  have hf := Int.floor_mono (show left + shift ≤ right + shift by linarith)
  have hi : (0 : ℤ) ≤ ⌊right + shift⌋ - ⌊left + shift⌋ := by omega
  unfold binQuota
  exact_mod_cast hi

theorem integral_binQuota (left right : ℝ) :
    (∫ u : ℝ in Set.Ico (0 : ℝ) 1, binQuota left right u) = right - left := by
  simp only [binQuota, Int.cast_sub]
  rw [integral_sub (Quotas.integrable_floor_unit_interval _)
      (Quotas.integrable_floor_unit_interval _),
    Quotas.integral_floor_unit_interval, Quotas.integral_floor_unit_interval]

/-- The independent-variable form of Hoeffding's estimate, built in three
steps: bounded variables have sub-Gaussian centered MGF, independent centered
MGFs add, and the Chernoff estimate gives the tail bound. -/
theorem independent_bounded_sum_upper_tail {Ω Index : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (jobs : Finset Index)
    (X : Index → Ω → ℝ) (lower upper : Index → ℝ)
    (hindep : iIndepFun X μ)
    (hmeas : ∀ i ∈ jobs, AEMeasurable (X i) μ)
    (hbounded : ∀ i ∈ jobs, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (lower i) (upper i))
    {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | u ≤ ∑ i ∈ jobs, (X i ω - ∫ z, X i z ∂μ)} ≤
      Real.exp (-u ^ 2 /
        (2 * ((∑ i ∈ jobs, ((‖upper i - lower i‖₊ / 2) ^ 2)) : ℝ≥0))) := by
  have hcentered : iIndepFun (fun i ω => X i ω - ∫ z, X i z ∂μ) μ :=
    hindep.comp (fun i x => x - ∫ z, X i z ∂μ) (by intro i; fun_prop)
  have hmgf : ∀ i ∈ jobs,
      HasSubgaussianMGF (fun ω => X i ω - ∫ z, X i z ∂μ)
        ((‖upper i - lower i‖₊ / 2) ^ 2) μ := by
    intro i hi
    exact hasSubgaussianMGF_of_mem_Icc (hmeas i hi) (hbounded i hi)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hcentered hmgf
  exact hsum.measure_ge_le hu

/-- Independent quotas, whatever the distributions of their marks, satisfy
the sharp width-one Hoeffding bound about their actual means. -/
theorem independent_bin_occupancy_upper_tail {Ω Index : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (jobs : Finset Index)
    (shift : Index → Ω → ℝ) (left right : Index → ℝ)
    (hindep : iIndepFun shift μ)
    (hmeas : ∀ i, AEMeasurable (shift i) μ)
    {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | (∑ i ∈ jobs, ∫ z, binQuota (left i) (right i) (shift i z) ∂μ) + u ≤
      ∑ i ∈ jobs, binQuota (left i) (right i) (shift i ω)} ≤
      Real.exp (-2 * u ^ 2 / (jobs.card : ℝ)) := by
  let X : Index → Ω → ℝ := fun i ω => binQuota (left i) (right i) (shift i ω)
  have hXindep : iIndepFun X μ :=
    hindep.comp (fun i => binQuota (left i) (right i))
      (fun i => measurable_binQuota (left i) (right i))
  have hXmeas : ∀ i ∈ jobs, AEMeasurable (X i) μ := by
    intro i hi
    exact (measurable_binQuota (left i) (right i)).comp_aemeasurable (hmeas i)
  have hXbounded : ∀ i ∈ jobs, ∀ᵐ ω ∂μ, X i ω ∈
      Set.Icc (⌊right i - left i⌋ : ℝ) ((⌊right i - left i⌋ : ℝ) + 1) := by
    intro i hi
    exact Filter.Eventually.of_forall fun ω => binQuota_mem_Icc _ _ _
  have h := independent_bounded_sum_upper_tail μ jobs X
    (fun i => (⌊right i - left i⌋ : ℝ))
    (fun i => (⌊right i - left i⌋ : ℝ) + 1) hXindep hXmeas hXbounded hu
  have hevent : {ω | (∑ i ∈ jobs, ∫ z, binQuota (left i) (right i) (shift i z) ∂μ) + u ≤
      ∑ i ∈ jobs, binQuota (left i) (right i) (shift i ω)} =
      {ω | u ≤ ∑ i ∈ jobs, (X i ω - ∫ z, X i z ∂μ)} := by
    ext ω
    simp only [Set.mem_setOf_eq, Finset.sum_sub_distrib, X]
    constructor <;> intro h <;> linarith
  rw [hevent]
  convert h using 1
  congr 1
  simp only [add_sub_cancel_left, nnnorm_one, one_div, Finset.sum_const, nsmul_eq_mul,
    NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat]
  ring

/-- A uniform mark has exactly the ideal quota mean. `IdentDistrib` supplies
the stated uniform law, not the desired mean as an extra hypothesis. -/
theorem uniform_binQuota_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (shift : Ω → ℝ) (left right : ℝ)
    (hlaw : IdentDistrib shift id μ (volume.restrict (Set.Ico (0 : ℝ) 1))) :
    (∫ ω, binQuota left right (shift ω) ∂μ) = right - left := by
  have h := (hlaw.comp (measurable_binQuota left right)).integral_eq
  calc
    (∫ ω, binQuota left right (shift ω) ∂μ) =
      ∫ u : ℝ in Set.Ico (0 : ℝ) 1, binQuota left right u := by
        simpa only [Function.comp_apply, id_eq] using h
    _ = right - left := integral_binQuota left right

/-- A fixed finite bin supplied by independent uniform job marks has this
fully verified occupancy estimate. It needs no asymptotic tail estimate as a
hypothesis. Inputs can be the normalized prefix endpoints in equation (4.3). -/
theorem independent_uniform_bin_occupancy_upper_tail {Ω Index : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (jobs : Finset Index) (shift : Index → Ω → ℝ) (left right : Index → ℝ)
    (hindep : iIndepFun shift μ)
    (hlaw : ∀ i, IdentDistrib (shift i) id μ (volume.restrict (Set.Ico (0 : ℝ) 1)))
    {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | (∑ i ∈ jobs, (right i - left i)) + u ≤
      ∑ i ∈ jobs, binQuota (left i) (right i) (shift i ω)} ≤
      Real.exp (-2 * u ^ 2 / (jobs.card : ℝ)) := by
  have hmeans : ∀ i, (∫ z, binQuota (left i) (right i) (shift i z) ∂μ) = right i - left i :=
    fun i => uniform_binQuota_mean μ (shift i) (left i) (right i) (hlaw i)
  have h := independent_bin_occupancy_upper_tail μ jobs shift left right hindep
    (fun i => (hlaw i).aemeasurable_fst) hu
  simpa only [hmeans] using h

/-- With no supplying jobs, a strictly positive excess is impossible; this
records the degenerate case without evaluating a tail formula at denominator zero. -/
theorem empty_bin_positive_deviation {Ω Index : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (shift : Index → Ω → ℝ) (left right : Index → ℝ)
    {u : ℝ} (hu : 0 < u) :
    μ.real {ω | (∑ i ∈ (∅ : Finset Index), (right i - left i)) + u ≤
      ∑ i ∈ (∅ : Finset Index), binQuota (left i) (right i) (shift i ω)} = 0 := by
  simp [not_le.mpr hu]

/-- A concrete independent sample space for `count` uniform job marks. This
model supplies independence and uniformity as proved facts, rather than hypotheses. -/
noncomputable def uniformMarks (count : ℕ) : Measure (Fin count → ℝ) :=
  Measure.pi (fun _ : Fin count => volume.restrict (Set.Ico (0 : ℝ) 1))

theorem uniformMarks_probability (count : ℕ) : IsProbabilityMeasure (uniformMarks count) := by
  letI := Quotas.unitInterval_probability
  unfold uniformMarks
  infer_instance

/-- A completely specified finite probability-space instance of the bin
occupancy estimate. All independence, law, measurability and expectation
obligations are discharged inside the proof. -/
theorem uniformMarks_bin_occupancy_upper_tail (count : ℕ) (left right : Fin count → ℝ)
    {u : ℝ} (hu : 0 ≤ u) :
    (uniformMarks count).real
      {ω | (∑ i, (right i - left i)) + u ≤ ∑ i, binQuota (left i) (right i) (ω i)} ≤
      Real.exp (-2 * u ^ 2 / (count : ℝ)) := by
  letI := Quotas.unitInterval_probability
  letI := uniformMarks_probability count
  have hindep : iIndepFun (fun (i : Fin count) (ω : Fin count → ℝ) => ω i)
      (uniformMarks count) := by
    exact iIndepFun_pi (μ := fun _ : Fin count => volume.restrict (Set.Ico (0 : ℝ) 1))
      (X := fun (_ : Fin count) (x : ℝ) => x) (fun _ => measurable_id.aemeasurable)
  have hlaw : ∀ i : Fin count,
      IdentDistrib (fun ω : Fin count → ℝ => ω i) id
        (uniformMarks count) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    intro i
    refine ⟨(measurable_pi_apply i).aemeasurable, measurable_id.aemeasurable, ?_⟩
    rw [Measure.map_id]
    exact (measurePreserving_eval
      (fun _ : Fin count => volume.restrict (Set.Ico (0 : ℝ) 1)) i).map_eq
  have h := independent_uniform_bin_occupancy_upper_tail (uniformMarks count)
    Finset.univ (fun (i : Fin count) (ω : Fin count → ℝ) => ω i)
    left right hindep hlaw hu
  simpa only [Finset.card_univ, Fintype.card_fin] using h

/-- With a deterministic upper bound on the mean load, the same model gives
a capacity failure bound. These are finite, explicit assumptions on the input
data, not an assumed probability estimate. -/
theorem uniformMarks_bin_capacity (count : ℕ) (left right : Fin count → ℝ)
    {meanBound capacity : ℝ} (hmean : (∑ i, (right i - left i)) ≤ meanBound)
    (hcapacity : meanBound ≤ capacity) :
    (uniformMarks count).real
      {ω | capacity ≤ ∑ i, binQuota (left i) (right i) (ω i)} ≤
      Real.exp (-2 * (capacity - meanBound) ^ 2 / (count : ℝ)) := by
  letI := uniformMarks_probability count
  have h := uniformMarks_bin_occupancy_upper_tail count left right
    (u := capacity - meanBound) (by linarith)
  refine le_trans (measureReal_mono ?_) h
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  linarith

/-- A bin-load formulation using the actual normalized quota data. The retained
lengths are positive and demands are natural numbers. The conclusion includes
nonnegativity of every quota and an explicit capacity estimate. -/
theorem uniformMarks_bin_capacity_of_fractional_load (count : ℕ)
    (offset retained : Fin count → ℝ) (demand : Fin count → ℕ)
    {binLength inputFraction capacityFraction : ℝ}
    (hretained : ∀ i, 0 < retained i) (hlength : 0 ≤ binLength)
    (hfractions : inputFraction ≤ capacityFraction)
    (hload : (∑ i, (demand i : ℝ) / retained i) ≤ inputFraction) :
    (∀ i (u : ℝ), 0 ≤ binQuota (offset i)
      (offset i + (demand i : ℝ) * binLength / retained i) u) ∧
    (uniformMarks count).real
      {ω | capacityFraction * binLength ≤
        ∑ i, binQuota (offset i)
          (offset i + (demand i : ℝ) * binLength / retained i) (ω i)} ≤
      Real.exp (-2 * ((capacityFraction - inputFraction) * binLength) ^ 2 /
        (count : ℝ)) := by
  constructor
  · intro i u
    apply binQuota_nonneg
    have hterm : 0 ≤ (demand i : ℝ) * binLength / retained i :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlength) (le_of_lt (hretained i))
    linarith
  · have hmean :
        (∑ i, ((offset i + (demand i : ℝ) * binLength / retained i) - offset i)) ≤
          inputFraction * binLength := by
      calc
        _ = (∑ i, (demand i : ℝ) / retained i) * binLength := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ ≤ inputFraction * binLength := mul_le_mul_of_nonneg_right hload hlength
    have h := uniformMarks_bin_capacity count offset
      (fun i => offset i + (demand i : ℝ) * binLength / retained i)
      hmean (mul_le_mul_of_nonneg_right hfractions hlength)
    convert h using 1
    congr 2
    ring

end TailPacking.Concentration
