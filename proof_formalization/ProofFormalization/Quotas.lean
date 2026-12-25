import Mathlib

/-!
# Deterministic parts of the randomized values allocation

This file formalizes the floor arithmetic in Lemma 4.1 of
`research/large_tail_paper.tex`, and the finite mass-budget calculation (9.13).
It does not assert the probability estimates or the tail packing theorem.
-/

namespace TailPacking.Quotas

open MeasureTheory

/-- Lebesgue measure restricted to `[0,1)` has total mass one. -/
theorem unitInterval_probability :
    IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  constructor
  simp [Real.volume_Ico]

/-- An integer quota is an increment of two consecutive rounded prefixes. -/
noncomputable def prefixQuota (values : ℕ → ℝ) (shift : ℝ) (j : ℕ) : ℤ :=
  ⌊values (j + 1) + shift⌋ - ⌊values j + shift⌋

/-- Increasing prefixes give nonnegative integer quotas, even when a quota is zero. -/
theorem prefixQuota_nonneg {values : ℕ → ℝ} (hprefix : Monotone values)
    (shift : ℝ) (j : ℕ) : 0 ≤ prefixQuota values shift j := by
  unfold prefixQuota
  have hij : values j ≤ values (j + 1) := hprefix (Nat.le_succ j)
  exact sub_nonneg.mpr (Int.floor_mono (by linarith))

/-- The sum telescopes before any conditions on the random shift are imposed. -/
theorem sum_prefixQuota (values : ℕ → ℝ) (shift : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, prefixQuota values shift j =
      ⌊values n + shift⌋ - ⌊values 0 + shift⌋ := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      unfold prefixQuota
      ring

/-- If the first values is zero and the last is the integer demand, the quotas
sum to exactly that demand. No positive lower bound on the demand is needed. -/
theorem sum_prefixQuota_eq_demand {values : ℕ → ℝ} {shift : ℝ} {n k : ℕ}
    (hzero : values 0 = 0) (hlast : values n = k)
    (hshift_zero : 0 ≤ shift) (hshift_one : shift < 1) :
    ∑ j ∈ Finset.range n, prefixQuota values shift j = (k : ℤ) := by
  rw [sum_prefixQuota, hzero, hlast]
  have hfloor : ⌊shift⌋ = (0 : ℤ) := Int.floor_eq_iff.mpr ⟨by simpa using hshift_zero,
    by simpa using hshift_one⟩
  rw [zero_add, Int.floor_natCast_add, hfloor]
  simp

/-- Rounding one values increment increases it by strictly less than one. -/
theorem prefixQuota_lt_increment_add_one (values : ℕ → ℝ) (shift : ℝ) (j : ℕ) :
    (prefixQuota values shift j : ℝ) < values (j + 1) - values j + 1 := by
  have hupper := Int.floor_le (values (j + 1) + shift)
  have hlower := Int.lt_floor_add_one (values j + shift)
  unfold prefixQuota
  push_cast
  linarith

/-- Moving a real argument upwards by less than one changes its floor by zero
or one. This is the elementary fact needed to control a shared random shift. -/
theorem floor_shift_increment {x u v : ℝ} (huv : u ≤ v) (hgap : v < u + 1) :
    0 ≤ ⌊x + v⌋ - ⌊x + u⌋ ∧ ⌊x + v⌋ - ⌊x + u⌋ ≤ (1 : ℤ) := by
  constructor
  · exact sub_nonneg.mpr (Int.floor_mono (by linarith))
  · have h := Int.floor_mono (show x + v ≤ x + u + 1 by linarith)
    rw [Int.floor_add_one] at h
    omega

/-- Changing the shift inside `[0,1)` changes an individual quota by at most
one. Quotas in distinct bins of the same job are not asserted independent. -/
theorem prefixQuota_shift_stability (values : ℕ → ℝ) (j : ℕ) {u v : ℝ}
    (hu_zero : 0 ≤ u) (hu_one : u < 1) (hv_zero : 0 ≤ v) (hv_one : v < 1) :
    |prefixQuota values u j - prefixQuota values v j| ≤ (1 : ℤ) := by
  rcases le_total u v with huv | hvu
  · have hgap : v < u + 1 := by linarith
    obtain ⟨ha₀, ha₁⟩ := floor_shift_increment (x := values (j + 1)) huv hgap
    obtain ⟨hb₀, hb₁⟩ := floor_shift_increment (x := values j) huv hgap
    unfold prefixQuota
    rw [abs_le]
    constructor <;> omega

  · have hgap : u < v + 1 := by linarith
    obtain ⟨ha₀, ha₁⟩ := floor_shift_increment (x := values (j + 1)) hvu hgap
    obtain ⟨hb₀, hb₁⟩ := floor_shift_increment (x := values j) hvu hgap
    unfold prefixQuota
    rw [abs_le]
    constructor <;> omega

/-- On the unit interval, a translated floor is a constant plus one indicator.
The half-open endpoints agree exactly with the paper's choice of the shift. -/
theorem floor_on_unit_interval (x : ℝ) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    (⌊x + u⌋ : ℝ) = (⌊x⌋ : ℝ) +
      (Set.Ico (1 - Int.fract x) 1).indicator (fun _ : ℝ => (1 : ℝ)) u := by
  have hx := Int.floor_add_fract x
  have hfzero := Int.fract_nonneg x
  have hfone := Int.fract_lt_one x
  by_cases hmem : u ∈ Set.Ico (1 - Int.fract x) 1
  · have hfloor : ⌊x + u⌋ = ⌊x⌋ + 1 := by
      apply Int.floor_eq_iff.mpr
      constructor <;> push_cast <;> linarith [hu.1, hu.2, hmem.1]
    rw [hfloor, Set.indicator_of_mem hmem]
    push_cast
    ring
  · have hlt : u < 1 - Int.fract x := by
      by_contra h
      exact hmem ⟨le_of_not_gt h, hu.2⟩
    have hfloor : ⌊x + u⌋ = ⌊x⌋ := by
      apply Int.floor_eq_iff.mpr
      constructor <;> linarith [hu.1, hu.2]
    rw [hfloor, Set.indicator_of_notMem hmem]
    simp

/-- The translated floor is integrable for the uniform probability measure on
`[0,1)`. Its total measure is one, so no normalization factor is missing. -/
theorem integrable_floor_unit_interval (x : ℝ) :
    IntegrableOn (fun u : ℝ => (⌊x + u⌋ : ℝ)) (Set.Ico (0 : ℝ) 1) := by
  have hc : IntegrableOn (fun _ : ℝ => (⌊x⌋ : ℝ)) (Set.Ico (0 : ℝ) 1) :=
    integrableOn_const (by simp [Real.volume_Ico])
  have hi : IntegrableOn
      ((Set.Ico (1 - Int.fract x) 1).indicator (fun _ : ℝ => (1 : ℝ)))
      (Set.Ico (0 : ℝ) 1) :=
    (integrableOn_const (by simp [Real.volume_Ico]) : IntegrableOn (fun _ : ℝ => (1 : ℝ))
      (Set.Ico (0 : ℝ) 1)).indicator measurableSet_Ico
  apply (hc.add hi).congr
  filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
  exact (floor_on_unit_interval x hu).symm

/-- The expectation identity used in Lemma 4.1, expressed as a Lebesgue set
integral on the half-open interval of length one. It holds for every real `x`,
including negative arguments and integer arguments. -/
theorem integral_floor_unit_interval (x : ℝ) :
    (∫ u : ℝ in Set.Ico (0 : ℝ) 1, (⌊x + u⌋ : ℝ)) = x := by
  have hc : IntegrableOn (fun _ : ℝ => (⌊x⌋ : ℝ)) (Set.Ico (0 : ℝ) 1) :=
    integrableOn_const (by simp [Real.volume_Ico])
  have hi : IntegrableOn
      ((Set.Ico (1 - Int.fract x) 1).indicator (fun _ : ℝ => (1 : ℝ)))
      (Set.Ico (0 : ℝ) 1) :=
    (integrableOn_const (by simp [Real.volume_Ico]) : IntegrableOn (fun _ : ℝ => (1 : ℝ))
      (Set.Ico (0 : ℝ) 1)).indicator measurableSet_Ico
  have hsub : Set.Ico (1 - Int.fract x) 1 ⊆ Set.Ico (0 : ℝ) 1 := by
    intro u hu
    exact ⟨by linarith [Int.fract_lt_one x, hu.1], hu.2⟩
  calc
    (∫ u : ℝ in Set.Ico (0 : ℝ) 1, (⌊x + u⌋ : ℝ)) =
        ∫ u : ℝ in Set.Ico (0 : ℝ) 1, (⌊x⌋ : ℝ) +
          (Set.Ico (1 - Int.fract x) 1).indicator (fun _ : ℝ => (1 : ℝ)) u :=
      setIntegral_congr_fun measurableSet_Ico (fun u hu => floor_on_unit_interval x hu)
    _ = x := by
      rw [integral_add hc hi, setIntegral_const, setIntegral_indicator measurableSet_Ico,
        Set.inter_eq_right.mpr hsub, setIntegral_const,
        Real.volume_real_Ico_of_le (by norm_num : (0 : ℝ) ≤ 1),
        Real.volume_real_Ico_of_le (by linarith [Int.fract_nonneg x] : 1 - Int.fract x ≤ 1)]
      simp only [smul_eq_mul]
      linarith [Int.floor_add_fract x]

/-- The expectation of one quota is exactly its unrounded prefix increment. -/
theorem integral_prefixQuota (values : ℕ → ℝ) (j : ℕ) :
    (∫ u : ℝ in Set.Ico (0 : ℝ) 1, (prefixQuota values u j : ℝ)) =
      values (j + 1) - values j := by
  simp only [prefixQuota, Int.cast_sub]
  rw [integral_sub (integrable_floor_unit_interval _) (integrable_floor_unit_interval _),
    integral_floor_unit_interval, integral_floor_unit_interval]

/-- The paper's normalized cumulative values `k C_j / L'`. -/
noncomputable def scaledPrefix (demand : ℕ) (total : ℝ) (cumulative : ℕ → ℝ)
    (j : ℕ) : ℝ := (demand : ℝ) * cumulative j / total

/-- The exact normalization used in equation (4.3) preserves the demand. -/
theorem scaledPrefix_exact_total {demand count : ℕ} {total shift : ℝ}
    {cumulative : ℕ → ℝ} (htotal : 0 < total)
    (hzero : cumulative 0 = 0) (hlast : cumulative count = total)
    (hshift_zero : 0 ≤ shift) (hshift_one : shift < 1) :
    ∑ j ∈ Finset.range count,
      prefixQuota (scaledPrefix demand total cumulative) shift j = (demand : ℤ) := by
  apply sum_prefixQuota_eq_demand
  · simp [scaledPrefix, hzero]
  · simp [scaledPrefix, hlast, ne_of_gt htotal]
  · exact hshift_zero
  · exact hshift_one

/-- Normalized cumulative lengths are monotone when the retained length is
positive. This includes demand zero and repeated cumulative lengths. -/
theorem scaledPrefix_monotone {demand : ℕ} {total : ℝ} {cumulative : ℕ → ℝ}
    (htotal : 0 < total) (hcumulative : Monotone cumulative) :
    Monotone (scaledPrefix demand total cumulative) := by
  intro i j hij
  unfold scaledPrefix
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hcumulative hij) (Nat.cast_nonneg demand))
    (le_of_lt htotal)

/-- The expected quota in a bin is `k` times its length divided by the total
retained length, as in equation (4.4). The bin length is the difference between
its adjacent cumulative lengths. -/
theorem scaledPrefix_expected_quota (demand : ℕ) (total : ℝ)
    (cumulative : ℕ → ℝ) (j : ℕ) :
    (∫ u : ℝ in Set.Ico (0 : ℝ) 1,
      (prefixQuota (scaledPrefix demand total cumulative) u j : ℝ)) =
      (demand : ℝ) * (cumulative (j + 1) - cumulative j) / total := by
  rw [integral_prefixQuota]
  unfold scaledPrefix
  ring

/-- All conclusions of the paper's randomized-rounding lemma, with the ideal
bin quota expressed using adjacent cumulative lengths. The upper bound here
is strict and hence implies the paper's non-strict bound. -/
theorem randomized_prefix_rounding {demand count : ℕ} {total shift : ℝ}
    {cumulative : ℕ → ℝ} (htotal : 0 < total)
    (hcumulative : ∀ j < count, cumulative j ≤ cumulative (j + 1))
    (hzero : cumulative 0 = 0)
    (hlast : cumulative count = total) (hshift : shift ∈ Set.Ico (0 : ℝ) 1) :
    (∑ j ∈ Finset.range count,
      prefixQuota (scaledPrefix demand total cumulative) shift j) = (demand : ℤ) ∧
    ∀ j < count,
      0 ≤ prefixQuota (scaledPrefix demand total cumulative) shift j ∧
      (prefixQuota (scaledPrefix demand total cumulative) shift j : ℝ) <
        (demand : ℝ) * (cumulative (j + 1) - cumulative j) / total + 1 ∧
      (∫ u : ℝ in Set.Ico (0 : ℝ) 1,
        (prefixQuota (scaledPrefix demand total cumulative) u j : ℝ)) =
        (demand : ℝ) * (cumulative (j + 1) - cumulative j) / total ∧
      ∀ u ∈ Set.Ico (0 : ℝ) 1, ∀ v ∈ Set.Ico (0 : ℝ) 1,
        |prefixQuota (scaledPrefix demand total cumulative) u j -
          prefixQuota (scaledPrefix demand total cumulative) v j| ≤ (1 : ℤ) := by
  constructor
  · exact scaledPrefix_exact_total htotal hzero hlast hshift.1 hshift.2
  · intro j hj
    have hincrement : scaledPrefix demand total cumulative j ≤
        scaledPrefix demand total cumulative (j + 1) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hcumulative j hj) (Nat.cast_nonneg demand))
        (le_of_lt htotal)
    have hquota : 0 ≤ prefixQuota (scaledPrefix demand total cumulative) shift j := by
      unfold prefixQuota
      exact sub_nonneg.mpr (Int.floor_mono (by linarith))
    refine ⟨hquota, ?_, scaledPrefix_expected_quota demand total cumulative j, ?_⟩
    · have h := prefixQuota_lt_increment_add_one
        (scaledPrefix demand total cumulative) shift j
      convert h using 1
      unfold scaledPrefix
      ring
    · intro u hu v hv
      exact prefixQuota_shift_stability _ _ hu.1 hu.2 hv.1 hv.2

/-- Equation (9.13), separated from the analytic and probabilistic estimates
needed to establish its per-job hypotheses. The remainder is an algebraic
quantity, so this inequality itself does not require it to be nonnegative. -/
theorem mass_partition_budget {Job Position : Type*} (jobs : Finset Job)
    (positions : Finset Position) (mass : Job → Position → ℝ)
    (weight : Position → ℝ) (output : Job → ℝ)
    (houtput : ∀ r ∈ jobs, output r ≤ ∑ i ∈ positions, mass r i * weight i) :
    (∑ r ∈ jobs, output r) +
        (∑ i ∈ positions, (1 - ∑ r ∈ jobs, mass r i) * weight i) ≤
      ∑ i ∈ positions, weight i := by
  have hsum := Finset.sum_le_sum houtput
  calc
    (∑ r ∈ jobs, output r) +
        (∑ i ∈ positions, (1 - ∑ r ∈ jobs, mass r i) * weight i) ≤
      (∑ r ∈ jobs, ∑ i ∈ positions, mass r i * weight i) +
        (∑ i ∈ positions, (1 - ∑ r ∈ jobs, mass r i) * weight i) :=
      add_le_add hsum le_rfl
    _ = ∑ i ∈ positions, weight i := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_mul]
      ring

end TailPacking.Quotas
