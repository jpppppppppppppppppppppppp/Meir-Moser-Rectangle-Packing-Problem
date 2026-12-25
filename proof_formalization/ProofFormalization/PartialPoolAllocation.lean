import ProofFormalization.PartialPoolBounds

namespace TailPacking.PartialPool

open Set MeasureTheory ProbabilityTheory FixedPoolPrincipal
open scoped ENNReal ProbabilityTheory BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000
local instance partialPermutationMeasurableSpace (size : ℕ) : MeasurableSpace (Equiv.Perm (Fin size)) := ⊤
local instance partialPermutationSingletonClass (size : ℕ) : MeasurableSingletonClass (Equiv.Perm (Fin size)) := ⟨fun _ => trivial⟩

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


theorem measurable_actualQuotas {jobs bins : ℕ} (P : Pool jobs bins) :
    Measurable (fun u : Fin jobs → ℝ => fun r b => actualQuota P r b (u r)) := by
  apply measurable_pi_lambda
  intro r
  apply measurable_pi_lambda
  intro b
  unfold actualQuota FixedPoolAverages.roundedQuota
  exact (measurable_of_countable Int.toNat).comp
    ((Int.measurable_floor.comp (measurable_const.add (measurable_pi_apply r))).sub
      (Int.measurable_floor.comp (measurable_const.add (measurable_pi_apply r))))

theorem measurableSet_quotaValid {jobs bins : ℕ} (P : Pool jobs bins) :
    MeasurableSet {u | QuotaValid P u} := by
  let A : Set (Fin jobs → Fin bins → ℕ) := {q | ∀ b, (∑ r, q r b) ≤ capacity P b}
  exact A.to_countable.measurableSet.preimage (measurable_actualQuotas P)

theorem measurable_averagedLoad {jobs bins : ℕ} (P : Pool jobs bins) (N : ℕ) :
    Measurable (averagedLoad P N) := by
  unfold averagedLoad FixedPoolAverages.algebraicObservable
  exact measurable_const.add (Finset.measurable_sum _ (fun r _ =>
    (QuotaObservable.measurable_jobObservable _ _ _ _).comp (measurable_pi_apply r)))

/-- Algebraic extensions are defined only to make the whole product-space event measurable.
For valid quotas they are precisely the actual labeled allocation observables. -/
def totalPermutedLoad {jobs bins : ℕ} (P : Pool jobs bins) (N : ℕ) (s : Source P) : ℝ :=
  if hv : QuotaValid P s.1 then permutedLoad P N s.1 hv s.2 else 0

def totalInheritedLoad {jobs bins : ℕ} (P : Pool jobs bins) (N : ℕ) (s : Source P) : ℝ :=
  if hv : QuotaValid P s.1 then inheritedLoad P N s.1 hv s.2 else 0

theorem measurable_totalPermutedLoad {jobs bins : ℕ} (P : Pool jobs bins) (N : ℕ) :
    Measurable (totalPermutedLoad P N) := by
  unfold totalPermutedLoad permutedLoad QuotaValid
  let f : (Fin jobs → Fin bins → ℕ) × (∀ b, Equiv.Perm (Fin (capacity P b))) → ℝ := fun x =>
    if hc : ∀ b, (∑ r, x.1 r b) ≤ capacity P b then
      ∑ b, ∑ i, FixedPoolAverages.numberedCost (fun r => x.1 r b) (capacity P b) (hc b)
        (fun r => load P N r b) (weight P N (1 / 1000) b) i (x.2 b i)
    else 0
  have h := (measurable_of_countable f).comp
    (((measurable_actualQuotas P).comp measurable_fst).prodMk measurable_snd)
  convert h using 1
  funext s
  by_cases hv : ∀ b, (∑ r, actualQuota P r b (s.1 r)) ≤ capacity P b <;>
    simp [f, hv]

theorem measurable_totalInheritedLoad {jobs bins : ℕ} (P : Pool jobs bins) (N : ℕ) :
    Measurable (totalInheritedLoad P N) := by
  unfold totalInheritedLoad inheritedLoad inheritedAt QuotaValid
  let f : (Fin jobs → Fin bins → ℕ) × (∀ b, Equiv.Perm (Fin (capacity P b))) → ℝ := fun x =>
    if hc : ∀ b, (∑ r, x.1 r b) ≤ capacity P b then
      ∑ y : Σ b, Fin (capacity P b),
        match BinLabels.owner (fun r => x.1 r y.1) (capacity P y.1) (hc y.1) (x.2 y.1) y.2 with
        | none => 0
        | some r => load P N r y.1 y.2
    else 0
  have h := (measurable_of_countable f).comp
    (((measurable_actualQuotas P).comp measurable_fst).prodMk measurable_snd)
  convert h using 1
  funext s
  by_cases hv : ∀ b, (∑ r, actualQuota P r b (s.1 r)) ≤ capacity P b
  · simp [f, hv]
  · simp [f, hv]


end
end TailPacking.PartialPool
