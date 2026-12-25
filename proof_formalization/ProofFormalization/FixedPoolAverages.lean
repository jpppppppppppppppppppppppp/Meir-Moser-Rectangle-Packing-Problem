import ProofFormalization.PermutationConcentration
import ProofFormalization.QuotaObservable

/-!
# Actual bin-label averages and the algebraic fixed-pool observable

Valid quotas determine actual distinguishable job copies and main copies.
Counting those copies proves the permutation mean, including empty bins.
The algebraic observable extends to all quota outcomes for integration.
-/

namespace TailPacking.FixedPoolAverages

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

def copyCost {Job : Type*} [Fintype Job] (quota : Job → ℕ) (capacity : ℕ)
    (load : Job → Fin capacity → ℝ) (weight : Fin capacity → ℝ)
    (position : Fin capacity) : BinAllocation.SlotCopies quota capacity → ℝ
  | Sum.inl copy => load copy.1 position
  | Sum.inr _ => weight position

def numberedCost {Job : Type*} [Fintype Job] (quota : Job → ℕ) (capacity : ℕ)
    (hcapacity : (∑ job, quota job) ≤ capacity)
    (load : Job → Fin capacity → ℝ) (weight : Fin capacity → ℝ)
    (position label : Fin capacity) : ℝ :=
  copyCost quota capacity load weight position (BinAllocation.slotEquiv quota capacity hcapacity label)

theorem sum_copyCost {Job : Type*} [Fintype Job] (quota : Job → ℕ) (capacity : ℕ)
    (load : Job → Fin capacity → ℝ) (weight : Fin capacity → ℝ) (position : Fin capacity) :
    (∑ copy : BinAllocation.SlotCopies quota capacity, copyCost quota capacity load weight position copy) =
      (∑ job, (quota job : ℝ) * load job position) +
        ((capacity - ∑ job, quota job : ℕ) : ℝ) * weight position := by
  change (∑ copy : (Σ job, Fin (quota job)) ⊕ Fin (capacity - ∑ job, quota job),
      copyCost quota capacity load weight position copy) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp [copyCost]

theorem sum_numberedCost {Job : Type*} [Fintype Job] (quota : Job → ℕ) (capacity : ℕ)
    (hcapacity : (∑ job, quota job) ≤ capacity)
    (load : Job → Fin capacity → ℝ) (weight : Fin capacity → ℝ) (position : Fin capacity) :
    (∑ label, numberedCost quota capacity hcapacity load weight position label) =
      (∑ job, (quota job : ℝ) * load job position) +
        ((capacity - ∑ job, quota job : ℕ) : ℝ) * weight position := by
  unfold numberedCost
  rw [Equiv.sum_comp]
  exact sum_copyCost quota capacity load weight position

def positionAverage {capacity : ℕ} (value : Fin capacity → ℝ) : ℝ :=
  (∑ position, value position) / (capacity : ℝ)

theorem capacity_mul_positionAverage {capacity : ℕ} (value : Fin capacity → ℝ) :
    (capacity : ℝ) * positionAverage value = ∑ position, value position := by
  rcases Nat.eq_zero_or_pos capacity with hzero | hpositive
  · subst capacity
    simp [positionAverage]
  · unfold positionAverage
    exact mul_div_cancel₀ _ (by exact_mod_cast hpositive.ne')

local instance permutationMeasurableSpace (capacity : ℕ) :
    MeasurableSpace (Equiv.Perm (Fin capacity)) := ⊤

/-- Counting actual distinguishable copies gives the weighted mixture mean.
No positive-capacity assumption is needed. -/
theorem actual_bin_permutation_mean {Job : Type*} [Fintype Job]
    (quota : Job → ℕ) (capacity : ℕ) (hcapacity : (∑ job, quota job) ≤ capacity)
    (load : Job → Fin capacity → ℝ) (weight : Fin capacity → ℝ) :
    (∫ permutation, (∑ position,
      numberedCost quota capacity hcapacity load weight position (permutation position))
      ∂PermutationConcentration.permutationLaw capacity) =
      (∑ job, (quota job : ℝ) * positionAverage (load job)) +
        ((capacity - ∑ job, quota job : ℕ) : ℝ) * positionAverage weight := by
  unfold PermutationConcentration.permutationLaw
  rw [BinAllocation.uniform_permutation_cost_mean]
  simp_rw [sum_numberedCost, Fintype.card_fin, add_div]
  rw [Finset.sum_add_distrib]
  congr 1
  · simp_rw [Finset.sum_div]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro job _
    unfold positionAverage
    rw [← Finset.sum_div, ← Finset.mul_sum]
    ring
  · unfold positionAverage
    rw [← Finset.sum_div, ← Finset.mul_sum]
    ring

/-- Equation (9.11), now derived from the actual bin permutation. The
subtraction is real-valued, whereas the preceding copy count was natural. -/
theorem actual_bin_permutation_mean_affine {Job : Type*} [Fintype Job]
    (quota : Job → ℕ) (capacity : ℕ) (hcapacity : (∑ job, quota job) ≤ capacity)
    (load : Job → Fin capacity → ℝ) (weight : Fin capacity → ℝ) :
    (∫ permutation, (∑ position,
      numberedCost quota capacity hcapacity load weight position (permutation position))
      ∂PermutationConcentration.permutationLaw capacity) =
      (capacity : ℝ) * positionAverage weight +
        ∑ job, (quota job : ℝ) * (positionAverage (load job) - positionAverage weight) := by
  rw [actual_bin_permutation_mean, Nat.cast_sub hcapacity, Nat.cast_sum]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

def roundedQuota (left right shift : ℝ) : ℕ :=
  (⌊right + shift⌋ - ⌊left + shift⌋ : ℤ).toNat

theorem roundedQuota_cast {left right : ℝ} (horder : left ≤ right) (shift : ℝ) :
    (roundedQuota left right shift : ℝ) = Concentration.binQuota left right shift := by
  have hnonneg : (0 : ℤ) ≤ ⌊right + shift⌋ - ⌊left + shift⌋ :=
    sub_nonneg.mpr (Int.floor_mono (show left + shift ≤ right + shift by linarith))
  have h := congrArg (fun integer : ℤ => (integer : ℝ)) (Int.toNat_of_nonneg hnonneg)
  simpa only [Int.cast_natCast] using h

theorem valid_quota_bin_mean {Job : Type*} [Fintype Job]
    (left right shift : Job → ℝ) (horder : ∀ job, left job ≤ right job)
    (capacity : ℕ) (hcapacity : (∑ job, roundedQuota (left job) (right job) (shift job)) ≤ capacity)
    (load : Job → Fin capacity → ℝ) (weight : Fin capacity → ℝ) :
    (∫ permutation, (∑ position,
      numberedCost (fun job => roundedQuota (left job) (right job) (shift job)) capacity hcapacity
        load weight position (permutation position)) ∂PermutationConcentration.permutationLaw capacity) =
      (capacity : ℝ) * positionAverage weight +
        ∑ job, Concentration.binQuota (left job) (right job) (shift job) *
          (positionAverage (load job) - positionAverage weight) := by
  rw [actual_bin_permutation_mean_affine]
  simp_rw [roundedQuota_cast (horder _)]

def algebraicObservable {Job : Type*} [Fintype Job] (binCount : ℕ)
    (capacity : Fin binCount → ℕ) (left right : Job → Fin binCount → ℝ)
    (load : Job → (bin : Fin binCount) → Fin (capacity bin) → ℝ)
    (weight : (bin : Fin binCount) → Fin (capacity bin) → ℝ) (shift : Job → ℝ) : ℝ :=
  (∑ bin, (capacity bin : ℝ) * positionAverage (weight bin)) +
    ∑ job, QuotaObservable.jobObservable binCount (left job) (right job)
      (fun bin => positionAverage (load job bin) - positionAverage (weight bin)) (shift job)

/-- For every valid fixed quota outcome, the actual product of bin
permutations has mean equal to the algebraic observable `Y`. -/
theorem actual_pool_permutation_mean {Job : Type*} [Fintype Job] (binCount : ℕ)
    (capacity : Fin binCount → ℕ) (left right : Job → Fin binCount → ℝ) (shift : Job → ℝ)
    (horder : ∀ job bin, left job bin ≤ right job bin)
    (hcapacity : ∀ bin, (∑ job, roundedQuota (left job bin) (right job bin) (shift job)) ≤ capacity bin)
    (load : Job → (bin : Fin binCount) → Fin (capacity bin) → ℝ)
    (weight : (bin : Fin binCount) → Fin (capacity bin) → ℝ) :
    (∫ sample : ∀ bin, Equiv.Perm (Fin (capacity bin)),
      (∑ bin, ∑ position,
        numberedCost (fun job => roundedQuota (left job bin) (right job bin) (shift job))
          (capacity bin) (hcapacity bin) (fun job => load job bin) (weight bin) position
            (sample bin position)) ∂PermutationConcentration.binPermutationLaw capacity) =
      algebraicObservable binCount capacity left right load weight shift := by
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  have hsingle (bin : Fin binCount) :
      (∫ sample : ∀ bin, Equiv.Perm (Fin (capacity bin)),
        (∑ position,
          numberedCost (fun job => roundedQuota (left job bin) (right job bin) (shift job))
            (capacity bin) (hcapacity bin) (fun job => load job bin) (weight bin) position
              (sample bin position)) ∂PermutationConcentration.binPermutationLaw capacity) =
        (capacity bin : ℝ) * positionAverage (weight bin) +
          ∑ job, Concentration.binQuota (left job bin) (right job bin) (shift job) *
            (positionAverage (load job bin) - positionAverage (weight bin)) := by
    let value : Equiv.Perm (Fin (capacity bin)) → ℝ := fun permutation =>
      ∑ position,
        numberedCost (fun job => roundedQuota (left job bin) (right job bin) (shift job))
          (capacity bin) (hcapacity bin) (fun job => load job bin) (weight bin) position
            (permutation position)
    have hmap := (measurePreserving_eval
      (fun bin => PermutationConcentration.permutationLaw (capacity bin)) bin).map_eq
    change (PermutationConcentration.binPermutationLaw capacity).map (fun sample => sample bin) =
      PermutationConcentration.permutationLaw (capacity bin) at hmap
    have hintegral := integral_map
      (μ := PermutationConcentration.binPermutationLaw capacity)
      (φ := fun sample => sample bin) (f := value)
      (measurable_pi_apply bin).aemeasurable (measurable_of_finite value).aestronglyMeasurable
    rw [hmap] at hintegral
    rw [← hintegral]
    exact valid_quota_bin_mean (fun job => left job bin) (fun job => right job bin) shift
      (fun job => horder job bin) (capacity bin) (hcapacity bin) (fun job => load job bin) (weight bin)
  simp_rw [hsingle]
  rw [Finset.sum_add_distrib]
  unfold algebraicObservable QuotaObservable.jobObservable
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro job _
  apply Finset.sum_congr rfl
  intro bin _
  ring

theorem integrable_jobObservable {Sample : Type*} [MeasurableSpace Sample]
    (prob : Measure Sample) [IsProbabilityMeasure prob] (shift : Sample → ℝ)
    (hlaw : IdentDistrib shift id prob (volume.restrict (Set.Ico (0 : ℝ) 1)))
    (binCount : ℕ) (left right coefficient : Fin binCount → ℝ) :
    Integrable (fun sample => QuotaObservable.jobObservable binCount left right coefficient
      (shift sample)) prob := by
  unfold QuotaObservable.jobObservable
  apply integrable_finset_sum
  intro bin _
  apply Integrable.const_mul
  exact Integrable.of_mem_Icc (⌊right bin - left bin⌋ : ℝ) ((⌊right bin - left bin⌋ : ℝ) + 1)
    ((Concentration.measurable_binQuota _ _).comp_aemeasurable hlaw.aemeasurable_fst)
    (ae_of_all _ fun sample => Concentration.binQuota_mem_Icc _ _ (shift sample))

/-- Integration is over every mark outcome, with no conditioning on quota
validity. Thus the algebraic extension on excessive quotas is essential. -/
theorem integral_algebraicObservable {Sample Job : Type*} [MeasurableSpace Sample] [Fintype Job]
    (prob : Measure Sample) [IsProbabilityMeasure prob] (shift : Job → Sample → ℝ)
    (hlaw : ∀ job, IdentDistrib (shift job) id prob (volume.restrict (Set.Ico (0 : ℝ) 1)))
    (binCount : ℕ) (capacity : Fin binCount → ℕ) (left right : Job → Fin binCount → ℝ)
    (load : Job → (bin : Fin binCount) → Fin (capacity bin) → ℝ)
    (weight : (bin : Fin binCount) → Fin (capacity bin) → ℝ) :
    (∫ sample, algebraicObservable binCount capacity left right load weight
      (fun job => shift job sample) ∂prob) =
      (∑ bin, (capacity bin : ℝ) * positionAverage (weight bin)) +
        ∑ job, ∑ bin, (positionAverage (load job bin) - positionAverage (weight bin)) *
          (right job bin - left job bin) := by
  have hint (job : Job) := integrable_jobObservable prob (shift job) (hlaw job) binCount
    (left job) (right job) (fun bin => positionAverage (load job bin) - positionAverage (weight bin))
  unfold algebraicObservable
  rw [integral_add (integrable_const _) (integrable_finset_sum _ (fun job _ => hint job)),
    integral_finset_sum _ (fun job _ => hint job)]
  simp only [integral_const, probReal_univ, one_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro job _
  exact QuotaObservable.integral_jobObservable prob (shift job) (hlaw job) binCount
    (left job) (right job) _

theorem average_difference_mass {capacity : ℕ} (load weight : Fin capacity → ℝ)
    {left right density : ℝ} (hmean : right - left = density * capacity) :
    (positionAverage load - positionAverage weight) * (right - left) =
      (∑ position, density * load position) - ∑ position, density * weight position := by
  rw [hmean]
  calc
    _ = density * ((capacity : ℝ) * positionAverage load -
        (capacity : ℝ) * positionAverage weight) := by ring
    _ = density * ((∑ position, load position) - ∑ position, weight position) := by
      rw [capacity_mul_positionAverage, capacity_mul_positionAverage]
    _ = _ := by rw [mul_sub, Finset.mul_sum, Finset.mul_sum]

/-- The mean is the nonnegative-mass partition of equation (9.13), expressed
on the actual dependent finite type of bin positions. -/
theorem integral_algebraicObservable_mass_partition {Sample Job : Type*}
    [MeasurableSpace Sample] [Fintype Job]
    (prob : Measure Sample) [IsProbabilityMeasure prob] (shift : Job → Sample → ℝ)
    (hlaw : ∀ job, IdentDistrib (shift job) id prob (volume.restrict (Set.Ico (0 : ℝ) 1)))
    (binCount : ℕ) (capacity : Fin binCount → ℕ) (left right density : Job → Fin binCount → ℝ)
    (hmean : ∀ job bin, right job bin - left job bin = density job bin * capacity bin)
    (load : Job → (bin : Fin binCount) → Fin (capacity bin) → ℝ)
    (weight : (bin : Fin binCount) → Fin (capacity bin) → ℝ) :
    (∫ sample, algebraicObservable binCount capacity left right load weight
      (fun job => shift job sample) ∂prob) =
      (∑ job, ∑ position : Σ bin, Fin (capacity bin),
        density job position.1 * load job position.1 position.2) +
        ∑ position : Σ bin, Fin (capacity bin),
          (1 - ∑ job, density job position.1) * weight position.1 position.2 := by
  rw [integral_algebraicObservable prob shift hlaw]
  simp_rw [average_difference_mass _ _ (hmean _ _), capacity_mul_positionAverage,
    Finset.sum_sub_distrib, Fintype.sum_sigma]
  have hcomm : (∑ job, ∑ bin, ∑ position, density job bin * weight bin position) =
      ∑ bin, ∑ position, (∑ job, density job bin) * weight bin position := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro bin _
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
  simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
  rw [hcomm]
  ring

/-- The per-job comparison from Section 9.3 implies the full mean budget.
It is an explicit deterministic input, not an assumed probability bound. -/
theorem integral_algebraicObservable_le_weights {Sample Job : Type*}
    [MeasurableSpace Sample] [Fintype Job]
    (prob : Measure Sample) [IsProbabilityMeasure prob] (shift : Job → Sample → ℝ)
    (hlaw : ∀ job, IdentDistrib (shift job) id prob (volume.restrict (Set.Ico (0 : ℝ) 1)))
    (binCount : ℕ) (capacity : Fin binCount → ℕ) (left right density : Job → Fin binCount → ℝ)
    (hmean : ∀ job bin, right job bin - left job bin = density job bin * capacity bin)
    (load : Job → (bin : Fin binCount) → Fin (capacity bin) → ℝ)
    (weight : (bin : Fin binCount) → Fin (capacity bin) → ℝ)
    (houtput : ∀ job,
      (∑ position : Σ bin, Fin (capacity bin), density job position.1 * load job position.1 position.2) ≤
        ∑ position : Σ bin, Fin (capacity bin), density job position.1 * weight position.1 position.2) :
    (∫ sample, algebraicObservable binCount capacity left right load weight
      (fun job => shift job sample) ∂prob) ≤
      ∑ position : Σ bin, Fin (capacity bin), weight position.1 position.2 := by
  rw [integral_algebraicObservable_mass_partition prob shift hlaw binCount capacity left right
    density hmean load weight]
  exact Quotas.mass_partition_budget Finset.univ Finset.univ
    (fun job (position : Σ bin, Fin (capacity bin)) => density job position.1)
    (fun position => weight position.1 position.2)
    (fun job => ∑ position : Σ bin, Fin (capacity bin),
      density job position.1 * load job position.1 position.2)
    (fun job _ => houtput job)

theorem numberedCost_mem_Icc {Job : Type*} [Fintype Job]
    (quota : Job → ℕ) (capacity : ℕ) (hcapacity : (∑ job, quota job) ≤ capacity)
    (load : Job → Fin capacity → ℝ) (weight : Fin capacity → ℝ) {bound : ℝ}
    (hload : ∀ job position, load job position ∈ Set.Icc (0 : ℝ) bound)
    (hweight : ∀ position, weight position ∈ Set.Icc (0 : ℝ) bound)
    (position label : Fin capacity) :
    numberedCost quota capacity hcapacity load weight position label ∈ Set.Icc (0 : ℝ) bound := by
  unfold numberedCost
  cases hcopy : BinAllocation.slotEquiv quota capacity hcapacity label with
  | inl copy => exact hload copy.1 position
  | inr copy => exact hweight position

theorem uniformMarks_coordinateLaw (count : ℕ) (job : Fin count) :
    IdentDistrib (fun sample : Fin count → ℝ => sample job) id
      (Concentration.uniformMarks count) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  letI := Quotas.unitInterval_probability
  refine ⟨(measurable_pi_apply job).aemeasurable, measurable_id.aemeasurable, ?_⟩
  rw [Measure.map_id]
  exact (measurePreserving_eval
    (fun _ : Fin count => volume.restrict (Set.Ico (0 : ℝ) 1)) job).map_eq

/-- The exact partition identity on the concrete product of uniform job
marks, without any supplied distribution or independence hypotheses. -/
theorem uniformMarks_mean_mass_partition (jobCount binCount : ℕ)
    (capacity : Fin binCount → ℕ) (left right density : Fin jobCount → Fin binCount → ℝ)
    (hmean : ∀ job bin, right job bin - left job bin = density job bin * capacity bin)
    (load : Fin jobCount → (bin : Fin binCount) → Fin (capacity bin) → ℝ)
    (weight : (bin : Fin binCount) → Fin (capacity bin) → ℝ) :
    (∫ sample, algebraicObservable binCount capacity left right load weight sample
      ∂Concentration.uniformMarks jobCount) =
      (∑ job, ∑ position : Σ bin, Fin (capacity bin),
        density job position.1 * load job position.1 position.2) +
        ∑ position : Σ bin, Fin (capacity bin),
          (1 - ∑ job, density job position.1) * weight position.1 position.2 := by
  letI := Concentration.uniformMarks_probability jobCount
  exact integral_algebraicObservable_mass_partition (Concentration.uniformMarks jobCount)
    (fun job sample => sample job) (uniformMarks_coordinateLaw jobCount) binCount capacity
    left right density hmean load weight

/-- The averaged main-position mass is nonnegative, and the actual uniform
mark average is at most the total comparison weight. The per-job analytic
comparison remains an explicit input from Section 9.3. -/
theorem fixed_pool_average_budget (jobCount binCount : ℕ)
    (capacity : Fin binCount → ℕ) (left right density : Fin jobCount → Fin binCount → ℝ)
    (hmean : ∀ job bin, right job bin - left job bin = density job bin * capacity bin)
    (load : Fin jobCount → (bin : Fin binCount) → Fin (capacity bin) → ℝ)
    (weight : (bin : Fin binCount) → Fin (capacity bin) → ℝ)
    (hinput : ∀ bin, (∑ job, density job bin) ≤ 1)
    (houtput : ∀ job,
      (∑ position : Σ bin, Fin (capacity bin), density job position.1 * load job position.1 position.2) ≤
        ∑ position : Σ bin, Fin (capacity bin), density job position.1 * weight position.1 position.2) :
    (∀ position : Σ bin, Fin (capacity bin), 0 ≤ 1 - ∑ job, density job position.1) ∧
      (∫ sample, algebraicObservable binCount capacity left right load weight sample
        ∂Concentration.uniformMarks jobCount) ≤
        ∑ position : Σ bin, Fin (capacity bin), weight position.1 position.2 := by
  letI := Concentration.uniformMarks_probability jobCount
  refine ⟨fun position => sub_nonneg.mpr (hinput position.1), ?_⟩
  exact integral_algebraicObservable_le_weights (Concentration.uniformMarks jobCount)
    (fun job sample => sample job) (uniformMarks_coordinateLaw jobCount) binCount capacity
    left right density hmean load weight houtput

/-- The permutation concentration theorem applied to the actual job-copy
and main-copy costs, centered at the proved algebraic mean `Y`. -/
theorem actual_pool_permutation_upper_tail {Job : Type*} [Fintype Job] (binCount : ℕ)
    (capacity : Fin binCount → ℕ) (left right : Job → Fin binCount → ℝ) (shift : Job → ℝ)
    (horder : ∀ job bin, left job bin ≤ right job bin)
    (hcapacity : ∀ bin, (∑ job, roundedQuota (left job bin) (right job bin) (shift job)) ≤ capacity bin)
    (load : Job → (bin : Fin binCount) → Fin (capacity bin) → ℝ)
    (weight : (bin : Fin binCount) → Fin (capacity bin) → ℝ) (bound : Fin binCount → ℝ)
    (hbound : ∀ bin, 0 ≤ bound bin)
    (hload : ∀ job bin position, load job bin position ∈ Set.Icc (0 : ℝ) (bound bin))
    (hweight : ∀ bin position, weight bin position ∈ Set.Icc (0 : ℝ) (bound bin))
    {deviation : ℝ} (hdeviation : 0 ≤ deviation) :
    (PermutationConcentration.binPermutationLaw capacity).real {sample |
      deviation ≤ (∑ bin, ∑ position,
        numberedCost (fun job => roundedQuota (left job bin) (right job bin) (shift job))
          (capacity bin) (hcapacity bin) (fun job => load job bin) (weight bin) position
            (sample bin position)) - algebraicObservable binCount capacity left right load weight shift} ≤
      Real.exp (-deviation ^ 2 / (2 * ∑ bin, (capacity bin : ℝ) * bound bin ^ 2)) := by
  let cost := fun bin => numberedCost
    (fun job => roundedQuota (left job bin) (right job bin) (shift job))
    (capacity bin) (hcapacity bin) (fun job => load job bin) (weight bin)
  have hcost : ∀ bin position label, cost bin position label ∈ Set.Icc (0 : ℝ) (bound bin) := by
    intro bin position label
    exact numberedCost_mem_Icc _ _ _ _ _ (fun job => hload job bin) (hweight bin) position label
  have htail := PermutationConcentration.bin_permutation_cost_upper_tail capacity cost bound
    hbound hcost hdeviation
  have hsingle (bin : Fin binCount) :
      (∑ position, (∑ label, cost bin position label) / (capacity bin : ℝ)) =
        (capacity bin : ℝ) * positionAverage (weight bin) +
          ∑ job, Concentration.binQuota (left job bin) (right job bin) (shift job) *
            (positionAverage (load job bin) - positionAverage (weight bin)) := by
    have h := valid_quota_bin_mean (fun job => left job bin) (fun job => right job bin) shift
      (fun job => horder job bin) (capacity bin) (hcapacity bin) (fun job => load job bin) (weight bin)
    unfold PermutationConcentration.permutationLaw at h
    rw [BinAllocation.uniform_permutation_cost_mean] at h
    simpa only [Fintype.card_fin] using h
  have hmeanSum : (∑ bin, ∑ position, (∑ label, cost bin position label) / (capacity bin : ℝ)) =
      algebraicObservable binCount capacity left right load weight shift := by
    simp_rw [hsingle]
    rw [Finset.sum_add_distrib]
    unfold algebraicObservable QuotaObservable.jobObservable
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro job _
    apply Finset.sum_congr rfl
    intro bin _
    ring
  simpa only [Finset.sum_sub_distrib, hmeanSum] using htail

end

end TailPacking.FixedPoolAverages
