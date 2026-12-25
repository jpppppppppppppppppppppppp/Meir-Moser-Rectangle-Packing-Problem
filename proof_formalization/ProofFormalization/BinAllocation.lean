import ProofFormalization.Concentration

/-!
# Actual finite bin allocation and uniform permutation averages

The copies used in Section 4 are distinct objects even when their job labels
coincide. This module constructs their placement and checks the marginal
averaging identity used in Section 9.
-/

namespace TailPacking.BinAllocation

open MeasureTheory ProbabilityTheory

noncomputable section

def SlotCopies {Job : Type*} [Fintype Job] (quota : Job → ℕ) (capacity : ℕ) :=
  (Σ r : Job, Fin (quota r)) ⊕ Fin (capacity - ∑ r, quota r)

instance {Job : Type*} [Fintype Job] (quota : Job → ℕ) (capacity : ℕ) :
    Fintype (SlotCopies quota capacity) := inferInstanceAs
      (Fintype ((Σ r : Job, Fin (quota r)) ⊕ Fin (capacity - ∑ r, quota r)))

theorem slotCopies_card {Job : Type*} [Fintype Job] (quota : Job → ℕ)
    (capacity : ℕ) (hcapacity : (∑ r, quota r) ≤ capacity) :
    Fintype.card (SlotCopies quota capacity) = capacity := by
  simp only [SlotCopies, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  omega

/-- A valid quota outcome gives an actual bijection from bin positions to
distinct job copies and main-position copies. Zero quotas and capacity zero
are allowed; the capacity inequality has its ordinary natural-number meaning. -/
def slotEquiv {Job : Type*} [Fintype Job] (quota : Job → ℕ)
    (capacity : ℕ) (hcapacity : (∑ r, quota r) ≤ capacity) :
    Fin capacity ≃ SlotCopies quota capacity :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, slotCopies_card quota capacity hcapacity])

def allocatedSlot {Job : Type*} [Fintype Job] (quota : Job → ℕ)
    (capacity : ℕ) (hcapacity : (∑ r, quota r) ≤ capacity)
    (r : Job) (copy : Fin (quota r)) : Fin capacity :=
  (slotEquiv quota capacity hcapacity).symm (Sum.inl ⟨r, copy⟩)

theorem allocatedSlot_injective {Job : Type*} [Fintype Job] (quota : Job → ℕ)
    (capacity : ℕ) (hcapacity : (∑ r, quota r) ≤ capacity) :
    Function.Injective (fun x : Σ r : Job, Fin (quota r) =>
      allocatedSlot quota capacity hcapacity x.1 x.2) := by
  intro x y h
  apply Sum.inl_injective
  exact (slotEquiv quota capacity hcapacity).symm.injective h

theorem allocatedSlot_disjoint_jobs {Job : Type*} [Fintype Job] (quota : Job → ℕ)
    (capacity : ℕ) (hcapacity : (∑ r, quota r) ≤ capacity)
    {r r' : Job} (hne : r ≠ r') (j : Fin (quota r)) (j' : Fin (quota r')) :
    allocatedSlot quota capacity hcapacity r j ≠
      allocatedSlot quota capacity hcapacity r' j' := by
  intro h
  have he : (⟨r, j⟩ : Σ r : Job, Fin (quota r)) = ⟨r', j'⟩ := by
    apply allocatedSlot_injective quota capacity hcapacity
    exact h
  exact hne (congrArg Sigma.fst he)

theorem permutation_average_same_position {α : Type*} [Fintype α]
    [DecidableEq α] (value : α → ℝ) (i j : α) :
    (∑ σ : Equiv.Perm α, value (σ i)) = ∑ σ : Equiv.Perm α, value (σ j) := by
  apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j))
  intro σ
  change value (σ i) = value ((σ * Equiv.swap i j) j)
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]

/-- Each position of a uniformly permuted bin sees the arithmetic mean of
the distinct labels. The equality is proved by a permutation reindexing and
double counting, with no assumed marginal-distribution formula. -/
theorem permutation_average {α : Type*} [Fintype α] [DecidableEq α]
    (value : α → ℝ) (i : α) :
    (∑ σ : Equiv.Perm α, value (σ i)) / (Fintype.card (Equiv.Perm α) : ℝ) =
      (∑ a : α, value a) / (Fintype.card α : ℝ) := by
  have hcount : (Fintype.card α : ℝ) * (∑ σ : Equiv.Perm α, value (σ i)) =
      (Fintype.card (Equiv.Perm α) : ℝ) * ∑ a : α, value a := by
    calc
      _ = ∑ j : α, ∑ σ : Equiv.Perm α, value (σ j) := by
        simp_rw [permutation_average_same_position value _ i]
        simp
      _ = ∑ σ : Equiv.Perm α, ∑ j : α, value (σ j) := Finset.sum_comm
      _ = _ := by simp only [Equiv.sum_comp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn : (Fintype.card α : ℝ) ≠ 0 := by
    have hn : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨i⟩
    exact_mod_cast hn.ne'
  have hp : (Fintype.card (Equiv.Perm α) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty (Equiv.Perm α))).ne'
  apply (div_eq_div_iff hp hn).2
  nlinarith

/-- Integration against the actual uniform probability measure on a finite
space agrees with the arithmetic mean. -/
theorem integral_uniform_fintype {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (value : α → ℝ) :
    (∫ a, value a ∂(PMF.uniformOfFintype α).toMeasure) =
      (∑ a : α, value a) / (Fintype.card α : ℝ) := by
  rw [integral_fintype value Integrable.of_finite]
  simp only [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  rw [← Finset.mul_sum]
  ring

theorem uniform_permutation_marginal {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)]
    (value : α → ℝ) (i : α) :
    (∫ σ : Equiv.Perm α, value (σ i) ∂(PMF.uniformOfFintype (Equiv.Perm α)).toMeasure) =
      (∑ a : α, value a) / (Fintype.card α : ℝ) := by
  rw [integral_uniform_fintype]
  exact permutation_average value i

/-- The expected sum of costs in a permuted bin is the sum of the positionwise
label means. Labels at distinct positions are not assumed independent. -/
theorem uniform_permutation_cost_mean {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)]
    (cost : α → α → ℝ) :
    (∫ σ : Equiv.Perm α, (∑ i : α, cost i (σ i))
      ∂(PMF.uniformOfFintype (Equiv.Perm α)).toMeasure) =
      ∑ i : α, (∑ label : α, cost i label) / (Fintype.card α : ℝ) := by
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  apply Finset.sum_congr rfl
  intro i _
  exact uniform_permutation_marginal (cost i) i

theorem permutation_swap_cost_change {α : Type*} [Fintype α] [DecidableEq α]
    (cost : α → α → ℝ) {bound : ℝ} (hbound : 0 ≤ bound)
    (hcost : ∀ i label, cost i label ∈ Set.Icc (0 : ℝ) bound)
    (σ : Equiv.Perm α) (a b : α) :
    |(∑ i : α, cost i ((σ * Equiv.swap a b) i)) -
      (∑ i : α, cost i (σ i))| ≤ 2 * bound := by
  let delta : α → ℝ := fun i => cost i ((σ * Equiv.swap a b) i) - cost i (σ i)
  have houtside : ∀ i ∉ ({a, b} : Finset α), delta i = 0 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have hia : i ≠ a := hi.1
    have hib : i ≠ b := hi.2
    simp [delta, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia hib]
  have hreduce : (∑ i : α, delta i) = ∑ i ∈ ({a, b} : Finset α), delta i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    exact houtside i hi
  have heach (i : α) : |delta i| ≤ bound := by
    have h1 := hcost i ((σ * Equiv.swap a b) i)
    have h2 := hcost i (σ i)
    dsimp [delta]
    simp only [Equiv.Perm.mul_apply] at h1
    exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  rw [← Finset.sum_sub_distrib]
  change |∑ i : α, delta i| ≤ _
  rw [hreduce]
  calc
    _ ≤ ∑ i ∈ ({a, b} : Finset α), |delta i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ ({a, b} : Finset α), bound := Finset.sum_le_sum (fun i _ => heach i)
    _ = (({a, b} : Finset α).card : ℝ) * bound := by simp
    _ ≤ 2 * bound := by
      apply mul_le_mul_of_nonneg_right _ hbound
      have hcard : ({a, b} : Finset α).card ≤ 2 := by
        by_cases hab : a = b <;> simp [hab]
      exact_mod_cast hcard

end

end TailPacking.BinAllocation
