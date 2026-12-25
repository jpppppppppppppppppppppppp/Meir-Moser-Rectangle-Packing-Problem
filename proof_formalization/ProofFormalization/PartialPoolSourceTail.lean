import ProofFormalization.PartialPoolOverflow
import ProofFormalization.SourceFreezeLocal

namespace TailPacking.PartialPool

open Set MeasureTheory ProbabilityTheory FixedPoolPrincipal
open scoped ENNReal ProbabilityTheory BigOperators

noncomputable section
set_option maxHeartbeats 800000
attribute [local instance] Classical.propDecidable
local instance sourceTailPermutationMeasurableSpace (size : ℕ) : MeasurableSpace (Equiv.Perm (Fin size)) := ⊤

/-- Only the allocation coordinates: a capacity failure or an excessive inherited-plus-main-weight observable. -/
def sourceAllocationBad {jobs bins : ℕ} (P : Pool jobs bins) (N : ℕ) : Set (Source P) :=
  {s | binOverflow P s.1 ∨ (83 / 100 : ℝ) ≤ totalPermutedLoad P N s}

theorem measurableSet_binOverflow {jobs bins : ℕ} (P : Pool jobs bins) :
    MeasurableSet {u | binOverflow P u} := by
  let A : Set (Fin jobs → Fin bins → ℕ) :=
    {q | ∃ b, (9 / 10 : ℝ) * capacity P b ≤ ∑ r, (q r b : ℝ)}
  exact A.to_countable.measurableSet.preimage (measurable_actualQuotas P)

theorem measurableSet_sourceAllocationBad {jobs bins : ℕ} (P : Pool jobs bins) (N : ℕ) :
    MeasurableSet (sourceAllocationBad P N) :=
  ((measurableSet_binOverflow P).preimage measurable_fst).union
    (measurableSet_le measurable_const (measurable_totalPermutedLoad P N))

/-- The source-only estimate uses the true quota and permutation laws, with no future main-group coordinates. -/
theorem eventually_source_allocation_tail (C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∃ N₀ : ℕ, ∃ S₀ : ℝ, ∀ N ≥ N₀, ∀ jobs bins : ℕ, ∀ P : Pool jobs bins, ∀ comparison : Finset ℕ,
      Valid P N S₀ C K comparison →
      (sourceLaw P).real (sourceAllocationBad P N) ≤
        3 * Real.exp (-fullPoolRate C * (N : ℝ) ^ (7 / 50 : ℝ)) := by
  obtain ⟨N₁, S₁, hcap⟩ := eventually_pool_overflow C K hC
  obtain ⟨N₂, S₂, hquota⟩ := eventually_quota_tail K hK
  obtain ⟨N₃, hperm⟩ := eventually_actual_permutation_tail K
  refine ⟨max 1 (max N₁ (max N₂ N₃)), max S₁ S₂, ?_⟩
  intro N hN jobs bins P comparison hP
  have hnreal : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₁ : N₁ ≤ N := by omega
  have hn₂ : N₂ ≤ N := by omega
  have hn₃ : N₃ ≤ N := by omega
  letI := Concentration.uniformMarks_probability jobs
  let μ := Concentration.uniformMarks jobs
  let ν := PermutationConcentration.binPermutationLaw (capacity P)
  let error := Real.exp (-fullPoolRate C * (N : ℝ) ^ (7 / 50 : ℝ))
  have herr : 0 ≤ error := Real.exp_nonneg _
  let E₀ : Set (Source P) := {u | binOverflow P u} ×ˢ univ
  let E₁ : Set (Fin jobs → ℝ) := {u | (82 / 100 : ℝ) ≤ averagedLoad P N u}
  let E₂ : Set (Source P) := {s | QuotaValid P s.1 ∧
    averagedLoad P N s.1 + (1 / 100 : ℝ) ≤ totalPermutedLoad P N s}
  have hE₂ : MeasurableSet E₂ :=
    ((measurableSet_quotaValid P).preimage measurable_fst).inter
      (measurableSet_le (((measurable_averagedLoad P N).comp measurable_fst).add measurable_const)
        (measurable_totalPermutedLoad P N))
  have hcapacity : (sourceLaw P).real E₀ ≤ error := by
    have ht := hcap N hn₁ jobs bins P comparison (hP.lower_scale_threshold (le_max_left S₁ S₂))
    have he : (sourceLaw P).real E₀ = μ.real {u | binOverflow P u} := by
      simp only [E₀, sourceLaw, measureReal_prod_prod, probReal_univ, mul_one, μ]
    rw [he]
    apply ht.trans
    apply Real.exp_le_exp.mpr
    have hp := Real.rpow_le_rpow_of_exponent_le hnreal (by norm_num : (7 / 50 : ℝ) ≤ 11 / 25)
    have hm := mul_le_mul (min_le_right principalRate (overflowRate C / 2)) hp
      (Real.rpow_nonneg (Nat.cast_nonneg N) _) ((half_pos (overflowRate_pos hC)).le)
    simpa only [neg_mul] using neg_le_neg hm
  have hfirst : μ.real E₁ ≤ error := by
    have ht := hquota N hn₂ jobs bins P C comparison (hP.lower_scale_threshold (le_max_right S₁ S₂))
      (1 / 100) (by norm_num)
    norm_num only [show (81 / 100 : ℝ) + 1 / 100 = 82 / 100 by norm_num,
      show ((1 / 100 : ℝ) ^ 2 / 38400) = principalRate by norm_num [principalRate]] at ht
    have ht' : μ.real E₁ ≤ Real.exp (-principalRate * (N : ℝ) ^ (7 / 50 : ℝ)) := by
      convert ht using 1; norm_num [μ, E₁, principalRate]
    apply ht'.trans
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_right (min_le_left principalRate (overflowRate C / 2))
      (Real.rpow_nonneg (Nat.cast_nonneg N) (7 / 50 : ℝ))
    simpa only [neg_mul] using neg_le_neg hm
  have hsecond : (sourceLaw P).real E₂ ≤ error := by
    apply product_bad_probability μ ν E₂ hE₂ herr
    intro marks
    by_cases hv : QuotaValid P marks
    · have ht := hperm N hn₃ jobs bins P hP.narrow_envelope marks hv (1 / 100) (by norm_num)
      have he : {p | (marks, p) ∈ E₂} =
          {p | averagedLoad P N marks + (1 / 100 : ℝ) ≤ permutedLoad P N marks hv p} := by
        ext p
        simp [E₂, totalPermutedLoad, hv]
      rw [he]
      apply ht.trans
      apply Real.exp_le_exp.mpr
      have hp := Real.rpow_le_rpow_of_exponent_le hnreal (by norm_num : (7 / 50 : ℝ) ≤ 3 / 10)
      have hcoeff : fullPoolRate C ≤ (1 / 100 : ℝ) ^ 2 / 9600 :=
        (min_le_left _ _).trans (by norm_num [principalRate])
      have hm := mul_le_mul hcoeff hp (Real.rpow_nonneg (Nat.cast_nonneg N) _)
        (by norm_num : 0 ≤ (1 / 100 : ℝ) ^ 2 / 9600)
      simpa only [neg_mul] using neg_le_neg hm
    · have he : {p | (marks, p) ∈ E₂} = ∅ := by ext p; simp [E₂, hv]
      rw [he]
      simpa using herr
  have hfirstJoint : (sourceLaw P).real (E₁ ×ˢ (univ : Set (∀ b, Equiv.Perm (Fin (capacity P b))))) ≤ error := by
    simpa only [sourceLaw, measureReal_prod_prod, probReal_univ, mul_one] using hfirst
  have hsub : sourceAllocationBad P N ⊆ E₀ ∪ (E₁ ×ˢ univ) ∪ E₂ := by
    intro s hs
    by_cases ho : binOverflow P s.1
    · exact Or.inl (Or.inl ⟨ho, mem_univ _⟩)
    · have hv : QuotaValid P s.1 := by
        by_contra hn
        exact ho (quotaInvalid_subset_binOverflow P hn)
      have hz : (83 / 100 : ℝ) ≤ totalPermutedLoad P N s := hs.resolve_left ho
      by_cases ha : (82 / 100 : ℝ) ≤ averagedLoad P N s.1
      · exact Or.inl (Or.inr ⟨ha, mem_univ _⟩)
      · exact Or.inr ⟨hv, by linarith⟩
  have hm := measureReal_mono (μ := sourceLaw P) hsub
  have hu₁ := measureReal_union_le (μ := sourceLaw P) E₀ (E₁ ×ˢ univ)
  have hu₂ := measureReal_union_le (μ := sourceLaw P) (E₀ ∪ (E₁ ×ˢ univ)) E₂
  change _ ≤ 3 * error
  linarith

/-- Source bounds transferred to actual unread coordinates on a past event.
The probability of the past event is retained as a multiplicative weight. -/
theorem eventually_frozen_source_allocation_tail (C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∃ N₀ : ℕ, ∃ S₀ : ℝ, ∀ N ≥ N₀, ∀ jobs bins : ℕ, ∀ P : Pool jobs bins, ∀ comparison : Finset ℕ,
      Valid P N S₀ C K comparison →
      ∀ (keys : Fin jobs ⊕ Fin bins → ℕ), Function.Injective keys →
      ∀ (decision : QueryMachine.Decision), (∀ j, Measurable (decision j)) →
      ∀ (t : ℕ) (event : Set (AdaptiveQueries.History t)), MeasurableSet event →
      (∀ sample, AdaptiveQueries.history (QueryMachine.policy decision) t sample ∈ event →
        ∀ j : Fin t, ∀ i, decision j.val (AdaptiveQueries.history (QueryMachine.policy decision) j.val sample) ≠ some (keys i)) →
      AdaptiveQueries.sampleLaw
        ((AdaptiveQueries.history (QueryMachine.policy decision) t) ⁻¹' event ∩
          (PoolSampling.sourceRandomness (QueryMachine.businessKey ∘ keys) (capacity P)) ⁻¹' sourceAllocationBad P N) ≤
        AdaptiveQueries.sampleLaw ((AdaptiveQueries.history (QueryMachine.policy decision) t) ⁻¹' event) *
          ENNReal.ofReal (3 * Real.exp (-fullPoolRate C * (N : ℝ) ^ (7 / 50 : ℝ))) := by
  obtain ⟨N₀, S₀, htail⟩ := eventually_source_allocation_tail C K hC hK
  refine ⟨N₀, S₀, ?_⟩
  intro N hN jobs bins P comparison hP keys hkeys decision hmeas t event hevent hnotrequested
  apply SourceFreeze.frozen_source_probability_on_event keys hkeys (capacity P) decision hmeas t
    event hevent hnotrequested (Prod.snd ⁻¹' sourceAllocationBad P N)
    ((measurableSet_sourceAllocationBad P N).preimage measurable_snd)
  intro h _
  change (sourceLaw P) (sourceAllocationBad P N) ≤ _
  rw [← ofReal_measureReal (μ := sourceLaw P) (s := sourceAllocationBad P N)]
  exact ENNReal.ofReal_le_ofReal (htail N hN jobs bins P comparison hP)

/-- The terminal comparison set is the actual set of unassigned positions, extended
by the empty set when a capacity failure has already made the allocation invalid. -/
def totalMainPositions {jobs bins : ℕ} (P : Pool jobs bins) (s : Source P) : Finset ℕ :=
  if hv : QuotaValid P s.1 then mainPositions P s.1 hv s.2 else ∅

theorem totalMainPositions_subset_positions {jobs bins : ℕ} (P : Pool jobs bins) (s : Source P) :
    totalMainPositions P s ⊆ positions P := by
  by_cases hv : QuotaValid P s.1
  · simpa only [totalMainPositions, dif_pos hv] using mainPositions_subset P s.1 hv s.2
  · simp [totalMainPositions, hv]

/-- Exact conservation identity used to combine source estimates with actual-query compensation. -/
theorem totalPermutedLoad_partition {jobs bins : ℕ} (P : Pool jobs bins) (N : ℕ) (s : Source P) :
    totalPermutedLoad P N s = totalInheritedLoad P N s +
      ∑ i ∈ totalMainPositions P s, positionWeight N (1 / 1000) i := by
  by_cases hv : QuotaValid P s.1
  · simpa only [totalPermutedLoad, totalInheritedLoad, totalMainPositions, dif_pos hv] using
      permutedLoad_partition P N s.1 hv s.2
  · simp [totalPermutedLoad, totalInheritedLoad, totalMainPositions, hv]

/-- This is a pointwise decomposition, requiring no independence between the
terminal source result and the adaptive main process. -/
theorem source_main_failure_inclusion {Ω : Type*} {jobs bins : ℕ} (P : Pool jobs bins) (N : ℕ)
    (source : Ω → Source P) (mainLoad : Ω → ℝ) :
    {sample | binOverflow P (source sample).1 ∨
      (85 / 100 : ℝ) ≤ totalInheritedLoad P N (source sample) + mainLoad sample} ⊆
      source ⁻¹' sourceAllocationBad P N ∪
      {sample | (∑ i ∈ totalMainPositions P (source sample), positionWeight N (1 / 1000) i) +
        (1 / 100 : ℝ) ≤ mainLoad sample} := by
  intro sample hs
  by_cases hb : source sample ∈ sourceAllocationBad P N
  · exact Or.inl hb
  · right
    have ho : ¬ binOverflow P (source sample).1 := fun h => hb (Or.inl h)
    have hz : totalPermutedLoad P N (source sample) < (83 / 100 : ℝ) :=
      lt_of_not_ge (fun h => hb (Or.inr h))
    have hp := hs.resolve_left ho
    have heq := totalPermutedLoad_partition P N (source sample)
    change (∑ i ∈ totalMainPositions P (source sample), positionWeight N (1 / 1000) i) +
      (1 / 100 : ℝ) ≤ mainLoad sample
    linarith

end
end TailPacking.PartialPool
