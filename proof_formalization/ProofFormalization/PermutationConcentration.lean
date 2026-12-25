import ProofFormalization.Azuma
import ProofFormalization.BinAllocation

/-!
# Concentration under uniform permutation exposure

Finite conditional expectations are computed on their actual information
fibers. This is the bridge between transposition couplings and the conditional
interval form of Azuma--Hoeffding.
-/

namespace TailPacking.PermutationConcentration

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory NNReal

noncomputable section

def informationFiber {Sample Key : Type*} [Fintype Sample]
    (key : Sample → Key) (sample : Sample) : Finset Sample := by
  classical
  exact Finset.univ.filter (fun other => key other = key sample)

theorem mem_informationFiber {Sample Key : Type*} [Fintype Sample]
    (key : Sample → Key) (sample other : Sample) :
    other ∈ informationFiber key sample ↔ key other = key sample := by
  classical
  simp [informationFiber]

theorem informationFiber_nonempty {Sample Key : Type*} [Fintype Sample]
    (key : Sample → Key) (sample : Sample) :
    (informationFiber key sample).Nonempty :=
  ⟨sample, (mem_informationFiber key sample sample).mpr rfl⟩

def fiberAverage {Sample Key : Type*} [Fintype Sample]
    (key : Sample → Key) (value : Sample → ℝ) (sample : Sample) : ℝ :=
  (∑ other ∈ informationFiber key sample, value other) /
    (informationFiber key sample).card

/-- Under the genuine uniform probability measure, conditioning on a finite
observable averages over its fiber. No conditional law is assumed. -/
theorem finite_condExp_eq_fiberAverage {Sample Key : Type*}
    [Fintype Sample] [Nonempty Sample]
    [full : MeasurableSpace Sample] [MeasurableSingletonClass Sample]
    [MeasurableSpace Key] [MeasurableSingletonClass Key]
    (key : Sample → Key) (value : Sample → ℝ) (sample : Sample) :
    ((PMF.uniformOfFintype Sample).toMeasure[
      value | (inferInstance : MeasurableSpace Key).comap key]) sample =
      fiberAverage key value sample := by
  classical
  let prob := (PMF.uniformOfFintype Sample).toMeasure
  have hkey : Measurable[full] key := measurable_of_countable key
  have hvalueInt : Integrable value prob := Integrable.of_finite
  let past := (inferInstance : MeasurableSpace Key).comap key
  letI : MeasurableSpace Sample := full
  have hpast : past ≤ full := hkey.comap_le
  let cell : Set Sample := {other | key other = key sample}
  have hcell : MeasurableSet[past] cell :=
    ⟨{key sample}, measurableSet_singleton _, rfl⟩
  have hconstant : ∀ other ∈ informationFiber key sample,
      prob[value | past] other = prob[value | past] sample := by
    intro other hother
    exact (stronglyMeasurable_condExp.measurable).factorsThrough
      ((mem_informationFiber key sample other).mp hother)
  have heq := setIntegral_condExp hpast hvalueInt hcell
  rw [← integral_indicator (hpast _ hcell), ← integral_indicator (hpast _ hcell),
    BinAllocation.integral_uniform_fintype,
    BinAllocation.integral_uniform_fintype] at heq
  have hn : (Fintype.card Sample : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hsum : (∑ other ∈ informationFiber key sample, prob[value | past] other) =
      ∑ other ∈ informationFiber key sample, value other := by
    have hcancel := (div_left_inj' hn).mp heq
    simpa [cell, Set.indicator, informationFiber, Finset.sum_filter] using hcancel
  rw [Finset.sum_congr rfl hconstant, Finset.sum_const, nsmul_eq_mul] at hsum
  change prob[value | past] sample = _
  unfold fiberAverage
  exact (eq_div_iff (by exact_mod_cast
    (Finset.card_pos.mpr (informationFiber_nonempty key sample)).ne')).mpr (by linarith)

/-- Fiberwise bijections transport uniform averages and preserve a pointwise
oscillation bound. -/
theorem fiberAverage_change_of_equiv {Sample Key : Type*} [Fintype Sample]
    (key : Sample → Key) (value : Sample → ℝ) (sample target : Sample)
    (coupling : Sample ≃ Sample)
    (hcoupling : ∀ other, key other = key sample ↔ key (coupling other) = key target)
    {bound : ℝ}
    (hchange : ∀ other ∈ informationFiber key sample,
      |value (coupling other) - value other| ≤ bound) :
    |fiberAverage key value target - fiberAverage key value sample| ≤ bound := by
  classical
  have hmem (other : Sample) : other ∈ informationFiber key sample ↔
      coupling other ∈ informationFiber key target := by
    simpa only [mem_informationFiber] using hcoupling other
  have hcard : (informationFiber key sample).card =
      (informationFiber key target).card := by
    apply Finset.card_bij (fun other _ => coupling other)
    · exact fun other h => (hmem other).mp h
    · exact fun _ _ _ _ h => coupling.injective h
    · intro other h
      exact ⟨coupling.symm other, (hmem _).mpr (by simpa using h), by simp⟩
  have hsum := Finset.sum_equiv coupling hmem
    (fun other _ => (rfl : value (coupling other) = value (coupling other)))
  have hc : (0 : ℝ) < (informationFiber key sample).card := by
    exact_mod_cast Finset.card_pos.mpr (informationFiber_nonempty key sample)
  unfold fiberAverage
  rw [← hsum, ← hcard, ← sub_div, abs_div, abs_of_pos hc]
  apply (div_le_iff₀ hc).mpr
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ other ∈ informationFiber key sample, |value (coupling other) - value other| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ informationFiber key sample, bound := Finset.sum_le_sum hchange
    _ = _ := by simp [mul_comm]

/-- A fiber-constant function is measurable for the information it uses. -/
theorem measurable_of_informationFiber {Sample Key Value : Type*}
    [MeasurableSpace Value] (key : Sample → Key) (value : Sample → Value)
    (hconstant : ∀ x y, key x = key y → value x = value y) :
    @Measurable Sample Value (MeasurableSpace.comap key ⊤) _ value := by
  intro event _
  refine ⟨key '' (value ⁻¹' event), trivial, ?_⟩
  ext sample
  constructor
  · rintro ⟨other, hother, hkey⟩
    change value sample ∈ event
    rwa [← hconstant other sample hkey]
  · intro hsample
    exact ⟨sample, hsample, rfl⟩

def prefixKey {size : ℕ} (time : ℕ) (permutation : Equiv.Perm (Fin size)) :
    Fin size → Option (Fin size) :=
  fun position => if position.val < time then some (permutation position) else none

theorem prefixKey_eq_iff {size time : ℕ} (first second : Equiv.Perm (Fin size)) :
    prefixKey time first = prefixKey time second ↔
      ∀ position : Fin size, position.val < time → first position = second position := by
  constructor
  · intro heq position hposition
    have := congrFun heq position
    simpa [prefixKey, hposition] using this
  · intro heq
    funext position
    by_cases hposition : position.val < time
    · simp [prefixKey, hposition, heq position hposition]
    · simp [prefixKey, hposition]

theorem prefixKey_mono {size earlier later : ℕ} (htime : earlier ≤ later)
    {first second : Equiv.Perm (Fin size)}
    (heq : prefixKey later first = prefixKey later second) :
    prefixKey earlier first = prefixKey earlier second := by
  apply (prefixKey_eq_iff first second).mpr
  intro position hposition
  exact (prefixKey_eq_iff first second).mp heq position (lt_of_lt_of_le hposition htime)

/-- Swapping the two candidate labels sends one next-exposure fiber to the
other, while fixing all previously revealed labels. -/
theorem swapped_prefix {size time : ℕ} (htime : time < size)
    {first second completion : Equiv.Perm (Fin size)}
    (hpast : prefixKey time first = prefixKey time second)
    (hcompletion : prefixKey (time + 1) completion = prefixKey (time + 1) first) :
    prefixKey (time + 1)
      (Equiv.swap (first ⟨time, htime⟩) (second ⟨time, htime⟩) * completion) =
      prefixKey (time + 1) second := by
  apply (prefixKey_eq_iff _ _).mpr
  intro position hposition
  have hcomp := (prefixKey_eq_iff _ _).mp hcompletion position hposition
  change Equiv.swap _ _ (completion position) = second position
  rw [hcomp]
  by_cases hcurrent : position.val = time
  · have hpositionEq : position = ⟨time, htime⟩ := Fin.ext hcurrent
    subst position
    exact Equiv.swap_apply_left _ _
  · have hearlier : position.val < time := by omega
    have hpastAt := (prefixKey_eq_iff _ _).mp hpast position hearlier
    have hne : position ≠ ⟨time, htime⟩ := fun heq => hcurrent (congrArg Fin.val heq)
    rw [Equiv.swap_apply_of_ne_of_ne (first.injective.ne hne)
      (by rw [hpastAt]; exact second.injective.ne hne)]
    exact hpastAt

theorem prefix_fiber_swap_coupling {size time : ℕ} (htime : time < size)
    {first second : Equiv.Perm (Fin size)}
    (hpast : prefixKey time first = prefixKey time second)
    (completion : Equiv.Perm (Fin size)) :
    prefixKey (time + 1) completion = prefixKey (time + 1) first ↔
      prefixKey (time + 1)
        (Equiv.swap (first ⟨time, htime⟩) (second ⟨time, htime⟩) * completion) =
        prefixKey (time + 1) second := by
  constructor
  · exact swapped_prefix htime hpast
  · intro heq
    have hback := swapped_prefix htime hpast.symm heq
    simpa only [Equiv.swap_comm (second ⟨time, htime⟩) (first ⟨time, htime⟩),
      ← mul_assoc, Equiv.swap_mul_self, one_mul] using hback

theorem informationFiber_eq {Sample Key : Type*} [Fintype Sample]
    (key : Sample → Key) {first second : Sample} (heq : key first = key second) :
    informationFiber key first = informationFiber key second := by
  classical
  ext other
  simp only [mem_informationFiber, heq]

def fiberMinimum {Sample Key : Type*} [Fintype Sample]
    (key : Sample → Key) (value : Sample → ℝ) (sample : Sample) : ℝ := by
  classical
  exact ((informationFiber key sample).image value).min'
    ((informationFiber_nonempty key sample).image value)

theorem fiberMinimum_measurable {Sample Key : Type*} [Fintype Sample]
    (key : Sample → Key) (value : Sample → ℝ) :
    @Measurable Sample ℝ (MeasurableSpace.comap key ⊤) _ (fiberMinimum key value) := by
  apply measurable_of_informationFiber
  intro first second heq
  simp only [fiberMinimum, informationFiber_eq key heq]

theorem mem_interval_of_fiber_oscillation {Sample Key : Type*} [Fintype Sample]
    (key : Sample → Key) (value : Sample → ℝ) {width : ℝ}
    (hoscillation : ∀ first second, key first = key second →
      |value first - value second| ≤ width) (sample : Sample) :
    value sample ∈ Set.Icc (fiberMinimum key value sample)
      (fiberMinimum key value sample + width) := by
  classical
  have hself : value sample ∈ (informationFiber key sample).image value :=
    Finset.mem_image.mpr ⟨sample, (mem_informationFiber key sample sample).mpr rfl, rfl⟩
  constructor
  · exact Finset.min'_le _ _ hself
  · have hmin := Finset.min'_mem ((informationFiber key sample).image value)
      ((informationFiber_nonempty key sample).image value)
    obtain ⟨other, hother, hvalue⟩ := Finset.mem_image.mp hmin
    have hosc := hoscillation sample other
      ((mem_informationFiber key sample other).mp hother).symm
    change value other = fiberMinimum key value sample at hvalue
    have hupp := (abs_le.mp hosc).2
    linarith

section Exposure

local instance permutationMeasurableSpace (size : ℕ) :
    MeasurableSpace (Equiv.Perm (Fin size)) := ⊤

local instance keyMeasurableSpace (size : ℕ) :
    MeasurableSpace (Fin size → Option (Fin size)) := ⊤

def exposureFiltration (size : ℕ) :
    Filtration ℕ (⊤ : MeasurableSpace (Equiv.Perm (Fin size))) where
  seq time := MeasurableSpace.comap (prefixKey time) ⊤
  mono' := by
    intro earlier later htime
    exact (measurable_of_informationFiber (prefixKey later) (prefixKey earlier)
      (fun _ _ heq => prefixKey_mono htime heq)).comap_le
  le' _ := le_top

def permutationLaw (size : ℕ) : Measure (Equiv.Perm (Fin size)) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin size))).toMeasure

instance permutationLaw_probability (size : ℕ) : IsProbabilityMeasure (permutationLaw size) := by
  unfold permutationLaw
  infer_instance

def exposureMean {size : ℕ} (value : Equiv.Perm (Fin size) → ℝ)
    (time : ℕ) : Equiv.Perm (Fin size) → ℝ :=
  (permutationLaw size)[value | exposureFiltration size time]

theorem exposureMean_eq_average {size : ℕ} (value : Equiv.Perm (Fin size) → ℝ)
    (time : ℕ) (sample : Equiv.Perm (Fin size)) :
    exposureMean value time sample = fiberAverage (prefixKey time) value sample :=
  finite_condExp_eq_fiberAverage (prefixKey time) value sample

/-- The transposition coupling bounds the entire conditional range after
the next revealed position; it does not assume independence of positions. -/
theorem exposureMean_oscillation {size time : ℕ} (htime : time < size)
    (value : Equiv.Perm (Fin size) → ℝ) {width : ℝ}
    (hchange : ∀ permutation a b,
      |value (Equiv.swap a b * permutation) - value permutation| ≤ width)
    (first second : Equiv.Perm (Fin size))
    (hpast : prefixKey time first = prefixKey time second) :
    |exposureMean value (time + 1) first - exposureMean value (time + 1) second| ≤ width := by
  rw [exposureMean_eq_average, exposureMean_eq_average]
  exact fiberAverage_change_of_equiv (prefixKey (time + 1)) value second first
    (Equiv.mulLeft (Equiv.swap (second ⟨time, htime⟩) (first ⟨time, htime⟩)))
    (prefix_fiber_swap_coupling htime hpast.symm) (fun completion _ => hchange completion _ _)

theorem exposureMean_zero {size : ℕ} (value : Equiv.Perm (Fin size) → ℝ)
    (sample : Equiv.Perm (Fin size)) :
    exposureMean value 0 sample = ∫ permutation, value permutation ∂permutationLaw size := by
  rw [exposureMean_eq_average, permutationLaw, BinAllocation.integral_uniform_fintype]
  have hcell : informationFiber (prefixKey 0) sample = Finset.univ := by
    ext other
    simp only [mem_informationFiber, Finset.mem_univ, iff_true]
    apply (prefixKey_eq_iff _ _).mpr
    intro position hposition
    omega
  simp [fiberAverage, hcell]

theorem exposureMean_terminal {size : ℕ} (value : Equiv.Perm (Fin size) → ℝ)
    (sample : Equiv.Perm (Fin size)) : exposureMean value size sample = value sample := by
  classical
  rw [exposureMean_eq_average]
  have hcell : informationFiber (prefixKey size) sample = {sample} := by
    ext other
    rw [mem_informationFiber, Finset.mem_singleton]
    constructor
    · intro heq
      apply Equiv.ext
      intro position
      exact (prefixKey_eq_iff _ _).mp heq position position.isLt
    · rintro rfl
      rfl
  simp [fiberAverage, hcell]

def exposureIncrement {size : ℕ} (value : Equiv.Perm (Fin size) → ℝ)
    (time : ℕ) (sample : Equiv.Perm (Fin size)) : ℝ :=
  exposureMean value (time + 1) sample - exposureMean value time sample

def exposureLower {size : ℕ} (value : Equiv.Perm (Fin size) → ℝ)
    (time : ℕ) (sample : Equiv.Perm (Fin size)) : ℝ :=
  fiberMinimum (prefixKey time) (exposureMean value (time + 1)) sample -
    exposureMean value time sample

theorem exposureIncrement_adapted {size : ℕ} (value : Equiv.Perm (Fin size) → ℝ)
    (time : ℕ) : Measurable[exposureFiltration size (time + 1)] (exposureIncrement value time) :=
  stronglyMeasurable_condExp.measurable.sub
    (stronglyMeasurable_condExp.measurable.mono ((exposureFiltration size).mono (Nat.le_succ time))
      le_rfl)

theorem exposureLower_measurable {size : ℕ} (value : Equiv.Perm (Fin size) → ℝ)
    (time : ℕ) : Measurable[exposureFiltration size time] (exposureLower value time) :=
  (fiberMinimum_measurable (prefixKey time) (exposureMean value (time + 1))).sub
    stronglyMeasurable_condExp.measurable

theorem exposureIncrement_interval {size time : ℕ} (htime : time < size)
    (value : Equiv.Perm (Fin size) → ℝ) {width : ℝ}
    (hchange : ∀ permutation a b,
      |value (Equiv.swap a b * permutation) - value permutation| ≤ width)
    (sample : Equiv.Perm (Fin size)) :
    exposureIncrement value time sample ∈ Set.Icc (exposureLower value time sample)
      (exposureLower value time sample + width) := by
  have hinterval := mem_interval_of_fiber_oscillation (prefixKey time)
    (exposureMean value (time + 1)) (exposureMean_oscillation htime value hchange) sample
  constructor <;> dsimp [exposureIncrement, exposureLower] <;>
    linarith [hinterval.1, hinterval.2]

theorem exposureIncrement_centered {size : ℕ} (value : Equiv.Perm (Fin size) → ℝ)
    (time : ℕ) :
    (permutationLaw size)[exposureIncrement value time | exposureFiltration size time] =ᵐ[
      permutationLaw size] 0 := by
  have hmart := martingale_condExp value (exposureFiltration size) (permutationLaw size)
  have hsub := condExp_sub (hmart.integrable (time + 1)) (hmart.integrable time)
    (exposureFiltration size time)
  have hnext := hmart.condExp_ae_eq (Nat.le_succ time)
  have hcurrent := hmart.condExp_ae_eq (le_refl time)
  filter_upwards [hsub, hnext, hcurrent] with sample hs hn hc
  change (permutationLaw size)[exposureIncrement value time | exposureFiltration size time] sample = 0
  change (permutationLaw size)[exposureIncrement value time | exposureFiltration size time] sample =
    _ - _ at hs
  rw [hs, hn, hc, sub_self]

theorem exposureIncrement_sum {size : ℕ} (value : Equiv.Perm (Fin size) → ℝ)
    (sample : Equiv.Perm (Fin size)) :
    (∑ time ∈ Finset.range size, exposureIncrement value time sample) =
      value sample - ∫ permutation, value permutation ∂permutationLaw size := by
  unfold exposureIncrement
  rw [Finset.sum_range_sub (fun time => exposureMean value time sample),
    exposureMean_terminal, exposureMean_zero]

/-- Uniform permutation concentration from a genuine sequential-exposure
coupling. The one-transposition sensitivity is the only boundedness hypothesis. -/
theorem uniform_permutation_hasSubgaussianMGF {size : ℕ}
    (value : Equiv.Perm (Fin size) → ℝ) {width : ℝ}
    (hchange : ∀ permutation a b,
      |value (Equiv.swap a b * permutation) - value permutation| ≤ width) :
    HasSubgaussianMGF
      (fun sample => value sample - ∫ permutation, value permutation ∂permutationLaw size)
      ((size : ℝ≥0) * (‖width‖₊ / 2) ^ 2) (permutationLaw size) := by
  have hconditional : ∀ time < size,
      HasCondSubgaussianMGF (exposureFiltration size time) ((exposureFiltration size).le time)
        (exposureIncrement value time) ((‖width‖₊ / 2) ^ 2) (permutationLaw size) := by
    intro time htime
    exact Azuma.conditional_hoeffding_of_interval (permutationLaw size)
      ((exposureFiltration size).le time)
      ((exposureIncrement_adapted value time).mono ((exposureFiltration size).le (time + 1)) le_rfl)
      Integrable.of_finite (exposureLower_measurable value time)
      (ae_of_all _ (exposureIncrement_interval htime value hchange))
      (exposureIncrement_centered value time)
  have hsum := Azuma.sum_hasSubgaussianMGF_of_conditional (permutationLaw size)
    (exposureFiltration size) (exposureIncrement value) (fun _ => (‖width‖₊ / 2) ^ 2) size
    (fun time _ => exposureIncrement_adapted value time) hconditional
  simpa only [exposureIncrement_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hsum

theorem uniform_permutation_upper_tail {size : ℕ}
    (value : Equiv.Perm (Fin size) → ℝ) {width deviation : ℝ}
    (hchange : ∀ permutation a b,
      |value (Equiv.swap a b * permutation) - value permutation| ≤ width)
    (hdeviation : 0 ≤ deviation) :
    (permutationLaw size).real {sample |
      deviation ≤ value sample - ∫ permutation, value permutation ∂permutationLaw size} ≤
      Real.exp (-2 * deviation ^ 2 / ((size : ℝ) * width ^ 2)) := by
  have htail := Azuma.conditional_interval_azuma (permutationLaw size) (exposureFiltration size)
    (exposureIncrement value) (exposureLower value) (fun _ => width) size
    (fun time _ => exposureIncrement_adapted value time)
    (fun _ _ => Integrable.of_finite)
    (fun time _ => exposureLower_measurable value time)
    (fun time htime => ae_of_all _ (exposureIncrement_interval htime value hchange))
    (fun time _ => exposureIncrement_centered value time) hdeviation
  simpa only [exposureIncrement_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using htail

/-- For a bin with `size` distinguishable labels and all position-label costs
in `[0,bound]`, the permutation fluctuation has denominator `2 size bound²`. -/
theorem uniform_permutation_cost_upper_tail {size : ℕ}
    (cost : Fin size → Fin size → ℝ) {bound deviation : ℝ}
    (hbound : 0 ≤ bound)
    (hcost : ∀ position label, cost position label ∈ Set.Icc (0 : ℝ) bound)
    (hdeviation : 0 ≤ deviation) :
    (permutationLaw size).real {sample |
      deviation ≤ (∑ position, cost position (sample position)) -
        ∑ position, (∑ label, cost position label) / (size : ℝ)} ≤
      Real.exp (-deviation ^ 2 / (2 * (size : ℝ) * bound ^ 2)) := by
  have hchange : ∀ (permutation : Equiv.Perm (Fin size)) (a b : Fin size),
      |(∑ position, cost position ((Equiv.swap a b * permutation) position)) -
        (∑ position, cost position (permutation position))| ≤ 2 * bound := by
    intro permutation a b
    rw [Equiv.swap_mul_eq_mul_swap]
    exact BinAllocation.permutation_swap_cost_change cost hbound hcost permutation _ _
  have htail := uniform_permutation_upper_tail
    (fun permutation => ∑ position, cost position (permutation position)) hchange hdeviation
  unfold permutationLaw at htail ⊢
  rw [BinAllocation.uniform_permutation_cost_mean] at htail
  simp only [Fintype.card_fin] at htail
  convert htail using 1
  congr 1
  simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]
  ring

theorem uniform_permutation_cost_hasSubgaussianMGF {size : ℕ}
    (cost : Fin size → Fin size → ℝ) {bound : ℝ}
    (hbound : 0 ≤ bound)
    (hcost : ∀ position label, cost position label ∈ Set.Icc (0 : ℝ) bound) :
    HasSubgaussianMGF (fun sample : Equiv.Perm (Fin size) =>
      (∑ position, cost position (sample position)) -
        ∑ position, (∑ label, cost position label) / (size : ℝ))
      ((size : ℝ≥0) * ‖bound‖₊ ^ 2) (permutationLaw size) := by
  have hchange : ∀ (permutation : Equiv.Perm (Fin size)) (a b : Fin size),
      |(∑ position, cost position ((Equiv.swap a b * permutation) position)) -
        (∑ position, cost position (permutation position))| ≤ 2 * bound := by
    intro permutation a b
    rw [Equiv.swap_mul_eq_mul_swap]
    exact BinAllocation.permutation_swap_cost_change cost hbound hcost permutation _ _
  have hmgf := uniform_permutation_hasSubgaussianMGF
    (fun permutation => ∑ position, cost position (permutation position)) hchange
  have hparameter : ((size : ℝ≥0) * (‖2 * bound‖₊ / 2) ^ 2) =
      ((size : ℝ≥0) * ‖bound‖₊ ^ 2) := by
    simp [nnnorm_mul]
  rw [hparameter] at hmgf
  unfold permutationLaw at hmgf ⊢
  rw [BinAllocation.uniform_permutation_cost_mean] at hmgf
  simpa only [Fintype.card_fin] using hmgf

theorem uniform_permutation_zero_width {size : ℕ}
    (value : Equiv.Perm (Fin size) → ℝ) {width deviation : ℝ}
    (hchange : ∀ permutation a b,
      |value (Equiv.swap a b * permutation) - value permutation| ≤ width)
    (hzero : (size : ℝ) * width ^ 2 = 0) (hdeviation : 0 < deviation) :
    (permutationLaw size).real {sample |
      deviation ≤ value sample - ∫ permutation, value permutation ∂permutationLaw size} = 0 := by
  have htail := Azuma.conditional_interval_zero_width (permutationLaw size) (exposureFiltration size)
    (exposureIncrement value) (exposureLower value) (fun _ => width) size
    (fun time _ => exposureIncrement_adapted value time)
    (fun _ _ => Integrable.of_finite)
    (fun time _ => exposureLower_measurable value time)
    (fun time htime => ae_of_all _ (exposureIncrement_interval htime value hchange))
    (fun time _ => exposureIncrement_centered value time)
    (by simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hzero) hdeviation
  simpa only [exposureIncrement_sum] using htail

def binPermutationLaw {Bin : Type*} [Fintype Bin] (size : Bin → ℕ) :
    Measure (∀ bin, Equiv.Perm (Fin (size bin))) :=
  Measure.pi (fun bin => permutationLaw (size bin))

instance binPermutationLaw_probability {Bin : Type*} [Fintype Bin] (size : Bin → ℕ) :
    IsProbabilityMeasure (binPermutationLaw size) := by
  unfold binPermutationLaw
  infer_instance

/-- The actual independent product of uniform bin permutations. Within each
bin the labels remain sampled without replacement. -/
theorem bin_permutation_cost_hasSubgaussianMGF {Bin : Type*} [Fintype Bin]
    (size : Bin → ℕ) (cost : (bin : Bin) → Fin (size bin) → Fin (size bin) → ℝ)
    (bound : Bin → ℝ) (hbound : ∀ bin, 0 ≤ bound bin)
    (hcost : ∀ bin position label, cost bin position label ∈ Set.Icc (0 : ℝ) (bound bin)) :
    HasSubgaussianMGF (fun sample : ∀ bin, Equiv.Perm (Fin (size bin)) =>
      ∑ bin, ((∑ position, cost bin position (sample bin position)) -
        ∑ position, (∑ label, cost bin position label) / (size bin : ℝ)))
      (∑ bin, (size bin : ℝ≥0) * ‖bound bin‖₊ ^ 2) (binPermutationLaw size) := by
  let centered := fun bin (permutation : Equiv.Perm (Fin (size bin))) =>
    (∑ position, cost bin position (permutation position)) -
      ∑ position, (∑ label, cost bin position label) / (size bin : ℝ)
  have hindep : iIndepFun (fun bin (sample : ∀ bin, Equiv.Perm (Fin (size bin))) =>
      centered bin (sample bin)) (binPermutationLaw size) :=
    iIndepFun_pi (μ := fun bin => permutationLaw (size bin))
      (X := centered) (fun bin => (measurable_of_finite (centered bin)).aemeasurable)
  have hmgf : ∀ bin,
      HasSubgaussianMGF (fun sample : ∀ bin, Equiv.Perm (Fin (size bin)) => centered bin (sample bin))
        ((size bin : ℝ≥0) * ‖bound bin‖₊ ^ 2) (binPermutationLaw size) := by
    intro bin
    have hsingle := uniform_permutation_cost_hasSubgaussianMGF (cost bin) (hbound bin) (hcost bin)
    have hmap := (measurePreserving_eval (fun bin => permutationLaw (size bin)) bin).map_eq
    change (binPermutationLaw size).map (fun sample => sample bin) = permutationLaw (size bin) at hmap
    rw [← hmap] at hsingle
    exact HasSubgaussianMGF.of_map (μ := binPermutationLaw size)
      (Y := fun sample => sample bin) (X := centered bin)
      (measurable_pi_apply bin).aemeasurable hsingle
  exact HasSubgaussianMGF.sum_of_iIndepFun hindep (fun bin _ => hmgf bin)

/-- Section 9.6 for any finite family of bins, with its exact variance-scale
budget `∑ size(bin) * bound(bin)^2`. Empty bins and zero costs are included. -/
theorem bin_permutation_cost_upper_tail {Bin : Type*} [Fintype Bin]
    (size : Bin → ℕ) (cost : (bin : Bin) → Fin (size bin) → Fin (size bin) → ℝ)
    (bound : Bin → ℝ) (hbound : ∀ bin, 0 ≤ bound bin)
    (hcost : ∀ bin position label, cost bin position label ∈ Set.Icc (0 : ℝ) (bound bin))
    {deviation : ℝ} (hdeviation : 0 ≤ deviation) :
    (binPermutationLaw size).real {sample |
      deviation ≤ ∑ bin, ((∑ position, cost bin position (sample bin position)) -
        ∑ position, (∑ label, cost bin position label) / (size bin : ℝ))} ≤
      Real.exp (-deviation ^ 2 / (2 * ∑ bin, (size bin : ℝ) * bound bin ^ 2)) := by
  have htail := (bin_permutation_cost_hasSubgaussianMGF size cost bound hbound hcost).measure_ge_le
    hdeviation
  simpa only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow,
    coe_nnnorm, Real.norm_eq_abs, sq_abs] using htail

theorem bin_permutation_cost_zero_budget {Bin : Type*} [Fintype Bin]
    (size : Bin → ℕ) (cost : (bin : Bin) → Fin (size bin) → Fin (size bin) → ℝ)
    (bound : Bin → ℝ) (hbound : ∀ bin, 0 ≤ bound bin)
    (hcost : ∀ bin position label, cost bin position label ∈ Set.Icc (0 : ℝ) (bound bin))
    (hzero : (∑ bin, (size bin : ℝ) * bound bin ^ 2) = 0)
    {deviation : ℝ} (hdeviation : 0 < deviation) :
    (binPermutationLaw size).real {sample |
      deviation ≤ ∑ bin, ((∑ position, cost bin position (sample bin position)) -
        ∑ position, (∑ label, cost bin position label) / (size bin : ℝ))} = 0 := by
  have hmgf := bin_permutation_cost_hasSubgaussianMGF size cost bound hbound hcost
  have hparameter : (∑ bin, (size bin : ℝ≥0) * ‖bound bin‖₊ ^ 2) = 0 := by
    apply NNReal.coe_injective
    simpa only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow,
      coe_nnnorm, Real.norm_eq_abs, sq_abs, NNReal.coe_zero] using hzero
  rw [hparameter] at hmgf
  have hae := hmgf.ae_eq_zero_of_hasSubgaussianMGF_zero
  have hevent : {sample | deviation ≤ ∑ bin,
      ((∑ position, cost bin position (sample bin position)) -
        ∑ position, (∑ label, cost bin position label) / (size bin : ℝ))} =ᵐ[binPermutationLaw size]
        (∅ : Set (∀ bin, Equiv.Perm (Fin (size bin)))) := by
    filter_upwards [hae] with sample hs
    apply propext
    change (deviation ≤ _) ↔ False
    change (∑ bin, ((∑ position, cost bin position (sample bin position)) -
      ∑ position, (∑ label, cost bin position label) / (size bin : ℝ))) = 0 at hs
    rw [hs]
    simp only [not_le.mpr hdeviation, iff_self]
  rw [measureReal_congr hevent, measureReal_empty]

/-- A deterministic upper bound on the variance-scale sum can replace the
exact sum, including the degenerate case where the exact sum vanishes. -/
theorem bin_permutation_cost_upper_tail_budget {Bin : Type*} [Fintype Bin]
    (size : Bin → ℕ) (cost : (bin : Bin) → Fin (size bin) → Fin (size bin) → ℝ)
    (bound : Bin → ℝ) (hbound : ∀ bin, 0 ≤ bound bin)
    (hcost : ∀ bin position label, cost bin position label ∈ Set.Icc (0 : ℝ) (bound bin))
    {budget deviation : ℝ} (hbudget : (∑ bin, (size bin : ℝ) * bound bin ^ 2) ≤ budget)
    (hdeviation : 0 < deviation) :
    (binPermutationLaw size).real {sample |
      deviation ≤ ∑ bin, ((∑ position, cost bin position (sample bin position)) -
        ∑ position, (∑ label, cost bin position label) / (size bin : ℝ))} ≤
      Real.exp (-deviation ^ 2 / (2 * budget)) := by
  have hnonneg : (0 : ℝ) ≤ ∑ bin, (size bin : ℝ) * bound bin ^ 2 :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  by_cases hzero : (∑ bin, (size bin : ℝ) * bound bin ^ 2) = 0
  · rw [bin_permutation_cost_zero_budget size cost bound hbound hcost hzero hdeviation]
    exact (Real.exp_pos _).le
  · have hpositive : (0 : ℝ) < ∑ bin, (size bin : ℝ) * bound bin ^ 2 := lt_of_le_of_ne hnonneg (Ne.symm hzero)
    have hbudgetPositive : 0 < budget := lt_of_lt_of_le hpositive hbudget
    apply (bin_permutation_cost_upper_tail size cost bound hbound hcost hdeviation.le).trans
    apply Real.exp_le_exp.mpr
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [sq_nonneg deviation]

end Exposure

end

end TailPacking.PermutationConcentration
