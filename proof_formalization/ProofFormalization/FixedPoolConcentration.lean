import ProofFormalization.FixedPoolBounds
import ProofFormalization.SparseQuotaObservable
import ProofFormalization.BinLabels

namespace TailPacking.FixedPoolPrincipal

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

/-- The actual algebraic quota observable of the fixed geometric pool. -/
def averagedLoad {jobs bins : ℕ} (P : Pool jobs bins) (N : ℕ) (u : Fin jobs → ℝ) : ℝ :=
  FixedPoolAverages.algebraicObservable bins (capacity P) (leftEndpoint P) (rightEndpoint P)
    (load P N) (weight P N (1 / 1000)) u

/-- First deviation layer: every cardinality, coefficient and mean estimate is
now obtained from actual geometry, occupancy and the narrow source interval. -/
theorem eventually_actual_quota_tail (K : ℝ) (hK : 0 ≤ K) :
    ∃ N₀ : ℕ, ∃ S₀ : ℝ, ∀ N ≥ N₀, ∀ jobs bins : ℕ, ∀ P : Pool jobs bins,
      ∀ widthConstant : ℝ, Valid P N S₀ widthConstant K → ∀ u : ℝ, 0 < u →
      (Concentration.uniformMarks jobs).real {marks | (81 / 100 : ℝ) + u ≤ averagedLoad P N marks} ≤
        Real.exp (-(u ^ 2 / 38400) * (N : ℝ) ^ (7 / 50 : ℝ)) := by
  obtain ⟨N₁, S₁, hmean⟩ := eventually_fixed_pool_mean K hK
  obtain ⟨N₂, hcount⟩ := eventually_pool_job_count K
  obtain ⟨N₃, hcoeff⟩ := eventually_pool_coefficient_bound K
  obtain ⟨N₄, hcoarse⟩ := eventually_envelope_coarse K
  obtain ⟨S₂, hsupport⟩ := eventually_support_card_bound
  refine ⟨max 1 (max N₁ (max N₂ (max N₃ N₄))), max S₁ S₂, ?_⟩
  intro N hN jobs bins P C hP u hu
  have hn1 : 1 ≤ N := by omega
  have hnreal : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn₁ : N₁ ≤ N := by omega
  have hn₂ : N₂ ≤ N := by omega
  have hn₃ : N₃ ≤ N := by omega
  have hn₄ : N₄ ≤ N := by omega
  letI := Concentration.uniformMarks_probability jobs
  letI := Quotas.unitInterval_probability
  have hindep : iIndepFun (fun (r : Fin jobs) (v : Fin jobs → ℝ) => v r)
      (Concentration.uniformMarks jobs) := by
    exact iIndepFun_pi (μ := fun _ : Fin jobs => volume.restrict (Ico (0 : ℝ) 1))
      (X := fun (_ : Fin jobs) (x : ℝ) => x) (fun _ => measurable_id.aemeasurable)
  have hjob := hcount N hn₂ jobs bins P (max S₁ S₂) C hP
  have hgeom := hcoarse N hn₄
  have hbins := hsupport N hn1 jobs bins P hP.complete_covered
    (fun r => (le_max_right S₁ S₂).trans (hP.scale_large r)) hP.initial_le_scale
    (fun i hi => (hgeom.2 i (hP.narrow_envelope i hi)).2)
  have hc := (hcoeff N hn₃ jobs bins P hP.narrow_envelope).2.2
  let coeff : Fin jobs → Fin bins → ℝ := fun r b =>
    FixedPoolAverages.positionAverage (load P N r b) -
      FixedPoolAverages.positionAverage (weight P N (1 / 1000) b)
  have htail := QuotaObservable.sparse_quota_observable_stretched_exponential
    (Concentration.uniformMarks jobs) Finset.univ bins (leftEndpoint P) (rightEndpoint P)
    coeff (support P) (fun r _ b hb => endpoints_equal_off_support P r b hb)
    (fun r v => v r) hindep (FixedPoolAverages.uniformMarks_coordinateLaw jobs)
    (N := (N : ℝ)) (Kjob := 3) (Kbin := 2) (Kheight := 40) (u := u)
    hnreal (by norm_num) (by norm_num) (by norm_num) hu
    (by simpa using hjob) (fun r _ => hbins r) (fun r _ b _ => hc r b)
  have hEY := hmean N hn₁ jobs bins P hP.complete_covered
    (fun r => (le_max_left S₁ S₂).trans (hP.scale_large r)) hP.initial_le_scale hP.narrow_envelope
  have hexact := FixedPoolAverages.integral_algebraicObservable
    (Concentration.uniformMarks jobs) (fun r v => v r)
    (FixedPoolAverages.uniformMarks_coordinateLaw jobs) bins (capacity P)
    (leftEndpoint P) (rightEndpoint P) (load P N) (weight P N (1 / 1000))
  rw [hexact] at hEY
  apply (measureReal_mono (μ := Concentration.uniformMarks jobs) ?_ (measure_ne_top _ _)).trans
    (by simpa only [show (2 * (3 : ℝ) * 2 ^ 2 * 40 ^ 2) = 38400 by norm_num] using htail)
  intro marks hmarks
  change (∑ r, ∑ b, coeff r b * (rightEndpoint P r b - leftEndpoint P r b)) + u ≤
    ∑ r, QuotaObservable.jobObservable bins (leftEndpoint P r) (rightEndpoint P r) (coeff r) (marks r)
  change (81 / 100 : ℝ) + u ≤ _ at hmarks
  dsimp [averagedLoad, FixedPoolAverages.algebraicObservable] at hmarks
  dsimp [coeff]
  linarith


/-- Capacity of every listed bin is positive, including boundary and empty-job cases. -/
theorem capacity_pos {jobs bins : ℕ} (P : Pool jobs bins) (b : Fin bins) : 1 ≤ capacity P b := by
  apply Bins.binLength_pos
  have h := Bins.binStart_lower P.initial P.initial_pos (P.binIndex b)
  have hm := P.initial_pos
  omega

theorem capacity_sum_eq_positions_card {jobs bins : ℕ} (P : Pool jobs bins) :
    (∑ b, capacity P b) = (positions P).card := by
  simp [positions, Fintype.card_sigma]

/-- Feasibility refers to the actual rounded quotas for this mark outcome. -/
def QuotaValid {jobs bins : ℕ} (P : Pool jobs bins) (marks : Fin jobs → ℝ) : Prop :=
  ∀ b, (∑ r, actualQuota P r b (marks r)) ≤ capacity P b

/-- The genuine permutation observable, with the unused slots charged their weight. -/
def permutedLoad {jobs bins : ℕ} (P : Pool jobs bins) (N : ℕ) (marks : Fin jobs → ℝ)
    (hvalid : QuotaValid P marks) (permutation : ∀ b, Equiv.Perm (Fin (capacity P b))) : ℝ :=
  ∑ b, ∑ i, FixedPoolAverages.numberedCost (fun r => actualQuota P r b (marks r))
    (capacity P b) (hvalid b) (fun r => load P N r b) (weight P N (1 / 1000) b)
      i (permutation b i)

/-- The second deviation layer follows from actual permutations and the
cardinality of actual positions, with exponent three tenths. -/
theorem eventually_actual_permutation_tail (K : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ jobs bins : ℕ, ∀ P : Pool jobs bins,
      (∀ i ∈ positions P,
        (N : ℝ) ^ (4 / 5 : ℝ) - K * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) ≤ (i : ℝ) ∧
        (i : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
          K * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ)) →
      ∀ marks : Fin jobs → ℝ, ∀ hvalid : QuotaValid P marks, ∀ u : ℝ, 0 < u →
      (PermutationConcentration.binPermutationLaw (capacity P)).real
        {permutation | averagedLoad P N marks + u ≤ permutedLoad P N marks hvalid permutation} ≤
        Real.exp (-(u ^ 2 / 9600) * (N : ℝ) ^ (3 / 10 : ℝ)) := by
  obtain ⟨N₁, hcoarse⟩ := eventually_envelope_coarse K
  obtain ⟨N₂, hcoeff⟩ := eventually_pool_coefficient_bound K
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN jobs bins P henvelope marks hvalid u hu
  have hgeom := hcoarse N ((le_max_left N₁ N₂).trans hN)
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hgeom.1
  have hn0 : (0 : ℝ) < N := zero_lt_one.trans_le hn1
  have hbounds := hcoeff N ((le_max_right N₁ N₂).trans hN) jobs bins P henvelope
  by_cases hbins : bins = 0
  · subst bins
    have hz : ∀ permutation, permutedLoad P N marks hvalid permutation = 0 := by
      intro permutation
      simp [permutedLoad]
    have hy : averagedLoad P N marks = 0 := by
      simp [averagedLoad, FixedPoolAverages.algebraicObservable, QuotaObservable.jobObservable]
    simp [hz, hy, not_le.mpr hu, Real.exp_nonneg]
  have hcard : ((positions P).card : ℝ) ≤ 3 * (N : ℝ) ^ (4 / 5 : ℝ) :=
    positions_card_bound (Real.one_le_rpow hn1 (by norm_num)) (positions P)
      (fun i hi => (hgeom.2 i (henvelope i hi)).2)
  have hcardpos : 0 < (positions P).card := by
    rw [← capacity_sum_eq_positions_card P]
    have hb : 0 < bins := Nat.pos_of_ne_zero hbins
    have hsingle := Finset.single_le_sum (fun b _ => Nat.zero_le (capacity P b))
      (Finset.mem_univ (⟨0, hb⟩ : Fin bins))
    exact (capacity_pos P ⟨0, hb⟩).trans hsingle
  have hcardposreal : (0 : ℝ) < (positions P).card := by exact_mod_cast hcardpos
  let bound : ℝ := 40 * (N : ℝ) ^ (-(11 / 20 : ℝ))
  have hbound : 0 < bound := by dsimp [bound]; positivity
  have hsum : (∑ b, (capacity P b : ℝ) * bound ^ 2) = (positions P).card * bound ^ 2 := by
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast capacity_sum_eq_positions_card P
  have hvar : (2 : ℝ) * (∑ b, (capacity P b : ℝ) * bound ^ 2) ≤
      9600 * (N : ℝ) ^ (-(3 / 10 : ℝ)) := by
    rw [hsum]
    have hp : (N : ℝ) ^ (4 / 5 : ℝ) * ((N : ℝ) ^ (-(11 / 20 : ℝ))) ^ 2 =
        (N : ℝ) ^ (-(3 / 10 : ℝ)) := by
      rw [← Real.rpow_mul_natCast hn0.le, ← Real.rpow_add hn0]
      norm_num
    calc
      _ ≤ 2 * (3 * (N : ℝ) ^ (4 / 5 : ℝ)) * bound ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hcard (sq_nonneg bound)]
      _ = _ := by dsimp [bound]; nlinarith [hp]
  have hden : 0 < (2 : ℝ) * (∑ b, (capacity P b : ℝ) * bound ^ 2) := by
    rw [hsum]
    positivity
  have htail := FixedPoolAverages.actual_pool_permutation_upper_tail bins (capacity P)
    (leftEndpoint P) (rightEndpoint P) marks (endpoints_ordered P) hvalid
    (load P N) (weight P N (1 / 1000)) (fun _ => bound) (fun _ => hbound.le)
    hbounds.1 hbounds.2.1 hu.le
  have hevents : {permutation | averagedLoad P N marks + u ≤ permutedLoad P N marks hvalid permutation} =
      {permutation | u ≤ permutedLoad P N marks hvalid permutation - averagedLoad P N marks} := by
    ext permutation
    simp only [mem_setOf_eq]
    constructor <;> intro h <;> linarith
  rw [hevents]
  apply htail.trans
  apply Real.exp_le_exp.mpr
  have hdiv := div_le_div_of_nonneg_left (sq_nonneg u) hden hvar
  have heq : u ^ 2 / (9600 * (N : ℝ) ^ (-(3 / 10 : ℝ))) =
      (u ^ 2 / 9600) * (N : ℝ) ^ (3 / 10 : ℝ) := by
    rw [Real.rpow_neg hn0.le]
    field_simp
  rw [heq] at hdiv
  simpa only [neg_div, neg_mul] using neg_le_neg hdiv


/-- Actual tile indices left for main groups after the sampled labels have been decoded. -/
def mainPositions {jobs bins : ℕ} (P : Pool jobs bins) (marks : Fin jobs → ℝ)
    (hvalid : QuotaValid P marks) (permutation : ∀ b, Equiv.Perm (Fin (capacity P b))) : Finset ℕ :=
  (Finset.univ.filter (fun x : Σ b, Fin (capacity P b) =>
    BinLabels.owner (fun r => actualQuota P r x.1 (marks r)) (capacity P x.1) (hvalid x.1)
      (permutation x.1) x.2 = none)).map (numbering P)

def inheritedAt {jobs bins : ℕ} (P : Pool jobs bins) (N : ℕ) (marks : Fin jobs → ℝ)
    (hvalid : QuotaValid P marks) (permutation : ∀ b, Equiv.Perm (Fin (capacity P b)))
    (x : Σ b, Fin (capacity P b)) : ℝ :=
  match BinLabels.owner (fun r => actualQuota P r x.1 (marks r)) (capacity P x.1)
      (hvalid x.1) (permutation x.1) x.2 with
  | none => 0
  | some r => load P N r x.1 x.2

def inheritedLoad {jobs bins : ℕ} (P : Pool jobs bins) (N : ℕ) (marks : Fin jobs → ℝ)
    (hvalid : QuotaValid P marks) (permutation : ∀ b, Equiv.Perm (Fin (capacity P b))) : ℝ :=
  ∑ x : Σ b, Fin (capacity P b), inheritedAt P N marks hvalid permutation x

theorem mainPositions_subset {jobs bins : ℕ} (P : Pool jobs bins) (marks : Fin jobs → ℝ)
    (hvalid : QuotaValid P marks) (permutation : ∀ b, Equiv.Perm (Fin (capacity P b))) :
    mainPositions P marks hvalid permutation ⊆ positions P := by
  exact Finset.map_subset_map.mpr (Finset.filter_subset _ _)

/-- An exact identity for actual labels, including zero inherited demand and empty bins. -/
theorem permutedLoad_partition {jobs bins : ℕ} (P : Pool jobs bins) (N : ℕ)
    (marks : Fin jobs → ℝ) (hvalid : QuotaValid P marks)
    (permutation : ∀ b, Equiv.Perm (Fin (capacity P b))) :
    permutedLoad P N marks hvalid permutation = inheritedLoad P N marks hvalid permutation +
      ∑ i ∈ mainPositions P marks hvalid permutation, positionWeight N (1 / 1000) i := by
  rw [permutedLoad, inheritedLoad, mainPositions, Finset.sum_map,
    Finset.sum_filter, ← Finset.sum_add_distrib, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro i _
  cases hc : BinAllocation.slotEquiv (fun r => actualQuota P r b (marks r))
      (capacity P b) (hvalid b) (permutation b i) with
  | inl copy => simp [FixedPoolAverages.numberedCost, FixedPoolAverages.copyCost,
      inheritedAt, BinLabels.owner, BinLabels.copyOwner, hc]
  | inr copy => simp [FixedPoolAverages.numberedCost, FixedPoolAverages.copyCost,
      inheritedAt, BinLabels.owner, BinLabels.copyOwner, hc, weight]

/-- The main-position budget is calculated from the actual remaining slots. -/
theorem eventually_mainPositions_weight_bound (K : ℝ) (hK : 0 ≤ K) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ jobs bins : ℕ, ∀ P : Pool jobs bins,
      (∀ i ∈ positions P,
        (N : ℝ) ^ (4 / 5 : ℝ) - K * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) ≤ (i : ℝ) ∧
        (i : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
          K * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ)) →
      ∀ marks : Fin jobs → ℝ, ∀ hvalid : QuotaValid P marks,
      ∀ permutation : ∀ b, Equiv.Perm (Fin (capacity P b)),
      (∑ i ∈ mainPositions P marks hvalid permutation, positionWeight N (1 / 1000) i) ∈
        Icc (0 : ℝ) (81 / 100 : ℝ) := by
  obtain ⟨N₀, hweight⟩ := eventually_total_weight_le K hK
  refine ⟨N₀, ?_⟩
  intro N hN jobs bins P henvelope marks hvalid permutation
  refine ⟨Finset.sum_nonneg (fun i _ => positionWeight_nonneg N i _ (by norm_num)), ?_⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg (mainPositions_subset P marks hvalid permutation)
    (fun i _ _ => positionWeight_nonneg N i _ (by norm_num))).trans
  exact hweight N hN (positions P) henvelope

/-- Combining three strict good inequalities leaves the required principal margin. -/
theorem three_layer_bad_inclusion {Ω : Type*} (Y Z X : Ω → ℝ) :
    {ω | (85 / 100 : ℝ) ≤ X ω} ⊆
      {ω | (82 / 100 : ℝ) ≤ Y ω} ∪
      {ω | Y ω + (1 / 100 : ℝ) ≤ Z ω} ∪
      {ω | Z ω + (1 / 100 : ℝ) ≤ X ω} := by
  intro ω hω
  by_contra hbad
  simp only [mem_union, mem_setOf_eq, not_or, not_le] at hbad
  dsimp at hω
  linarith [hbad.1.1, hbad.1.2, hbad.2]


local instance : MeasurableSpace (Finset ℕ) := ⊤
local instance : MeasurableSingletonClass (Finset ℕ) := ⟨fun _ => trivial⟩

/-- Third layer for actual remaining main slots and genuinely fresh adaptive group marks.
The conditional mean and common increment bound are derived by MainGroupProcess. -/
theorem eventually_actual_main_group_tail (K : ℝ) (hK : 0 ≤ K) :
    ∃ N₀ : ℕ, ∃ Z₀ : ℝ, ∀ N ≥ N₀, ∀ jobs bins : ℕ, ∀ P : Pool jobs bins,
      (∀ i ∈ positions P,
        (N : ℝ) ^ (4 / 5 : ℝ) - K * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) ≤ (i : ℝ) ∧
        (i : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
          K * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ)) →
      ∀ marks : Fin jobs → ℝ, ∀ hvalid : QuotaValid P marks,
      ∀ permutation : ∀ b, Equiv.Perm (Fin (capacity P b)),
      ∀ {Ω : Type} {full : MeasurableSpace Ω} (prob : Measure Ω) [IsProbabilityMeasure prob]
        (F : Filtration ℕ full) (members : ℕ → Ω → Finset ℕ) (z mark : ℕ → Ω → ℝ)
        (time : ℕ) (u : ℝ), 0 < u →
      (∀ j < time, Measurable[F j] (members j)) →
      (∀ j < time, Measurable[F j] (z j)) →
      (∀ j < time, Measurable[F (j + 1)] (mark j)) →
      (∀ j < time, Indep (F j) ((borel ℝ).comap (mark j)) prob) →
      (∀ j < time, prob.map (mark j) = MainGroups.unitLaw) →
      (∀ j < time, ∀ ω, Z₀ ≤ z j ω ∧ (1 / 2 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) ≤ z j ω ∧
        z j ω ≤ 2 * (N : ℝ) ^ (4 / 5 : ℝ) ∧
        ∀ i ∈ members j ω, 1 ≤ i ∧ z j ω ≤ (i : ℝ)) →
      (∀ ω, ∀ j < time, members j ω ⊆ mainPositions P marks hvalid permutation) →
      (∀ ω, (↑(Finset.range time) : Set ℕ).PairwiseDisjoint (fun j => members j ω)) →
      prob.real {ω | permutedLoad P N marks hvalid permutation + u ≤
        inheritedLoad P N marks hvalid permutation + ∑ j ∈ Finset.range time,
          MainGroups.groupLoad N (members j ω) (z j ω) (mark j ω)} ≤
      Real.exp (-(u ^ 2 / (256 * ((81 / 100 : ℝ) + u / 3))) * (N : ℝ) ^ (1 / 5 : ℝ)) := by
  obtain ⟨N₁, Z₀, hgroups⟩ := MainGroups.eventually_adaptive_group_upper_tail (1 / 1000) (by norm_num)
  obtain ⟨N₂, hweight⟩ := eventually_mainPositions_weight_bound K hK
  refine ⟨max N₁ N₂, Z₀, ?_⟩
  intro N hN jobs bins P henvelope marks hvalid permutation Ω full prob hprob F members z mark
    time u hu hmembers hz hmark hindep hlaw hgeom hsub hdisjoint
  let M : ℝ := ∑ i ∈ mainPositions P marks hvalid permutation, positionWeight N (1 / 1000) i
  have hM := hweight N ((le_max_right N₁ N₂).trans hN) jobs bins P henvelope marks hvalid permutation
  have ht := hgroups N ((le_max_left N₁ N₂).trans hN) prob F members z mark time
    (mainPositions P marks hvalid permutation) M u hM.1 hu
    hmembers hz hmark hindep hlaw hgeom hsub hdisjoint le_rfl
  have hevent : {ω | permutedLoad P N marks hvalid permutation + u ≤
      inheritedLoad P N marks hvalid permutation + ∑ j ∈ Finset.range time,
        MainGroups.groupLoad N (members j ω) (z j ω) (mark j ω)} =
      {ω | M + u ≤ ∑ j ∈ Finset.range time,
        MainGroups.groupLoad N (members j ω) (z j ω) (mark j ω)} := by
    ext ω
    rw [permutedLoad_partition P N marks hvalid permutation]
    dsimp [M]
    constructor <;> intro h <;> linarith
  rw [hevent]
  apply ht.trans
  apply Real.exp_le_exp.mpr
  have hden : 0 < 256 * (M + u / 3) := by dsimp [M]; nlinarith [hM.1]
  have hdenle : 256 * (M + u / 3) ≤ 256 * ((81 / 100 : ℝ) + u / 3) := by
    dsimp [M]
    linarith [hM.2]
  exact mul_le_mul_of_nonneg_right (neg_le_neg
    (div_le_div_of_nonneg_left (sq_nonneg u) hden hdenle)) (by positivity)

end
end TailPacking.FixedPoolPrincipal
