import ProofFormalization.ActualSourcePoolData
import ProofFormalization.JobLabelReindexing

/-! The literal per-bin job labels and the global source-pool labels agree
after a quota-dependent permutation of numbered slots. This correction is
essential: the two finite enumerations are not definitionally identical. -/

namespace TailPacking.ActualSourcePool

open PackingState Scheduling FixedPoolPrincipal MeasureTheory
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000
local instance permutationMeasurableSpace (size : ℕ) : MeasurableSpace (Equiv.Perm (Fin size)) := ⊤
local instance permutationSingletonClass (size : ℕ) : MeasurableSingletonClass (Equiv.Perm (Fin size)) :=
  ⟨fun _ => trivial⟩

def binSupported (registry : Registry) (m : ℕ) (bins : Finset ℕ)
    (b : Fin bins.card) (r : Fin (sourceKeys registry m bins).card) : Prop :=
  bins.orderEmbOfFin rfl b ∈ Bins.completeBins m (registry.records (jobKey registry m bins r)).height

def binJobEquiv (registry : Registry) (m : ℕ) (bins : Finset ℕ) (b : Fin bins.card) :
    {r // binSupported registry m bins b r} ≃
      ↥(BinRevelation.pool registry m (bins.orderEmbOfFin rfl b)) where
  toFun r := ⟨jobKey registry m bins r.val,
    (mem_binPool_iff registry m bins _ (bins.orderEmbOfFin_mem rfl b) _).mpr
      ⟨jobKey_mem registry m bins r.val, r.property⟩⟩
  invFun key :=
    let hkey := (mem_binPool_iff registry m bins _ (bins.orderEmbOfFin_mem rfl b) key.val).mp key.property
    ⟨(sourceKeys registry m bins).equivFin ⟨key.val, hkey.1⟩, by
      simpa only [binSupported, jobKey, Equiv.symm_apply_apply] using hkey.2⟩
  left_inv r := by
    apply Subtype.ext
    exact (sourceKeys registry m bins).equivFin.apply_symm_apply r.val
  right_inv key := by
    apply Subtype.ext
    change jobKey registry m bins ((sourceKeys registry m bins).equivFin _) = key.val
    simp only [jobKey, Equiv.symm_apply_apply]

@[simp] theorem binJobEquiv_val (registry : Registry) (m : ℕ) (bins : Finset ℕ)
    (b : Fin bins.card) (r : {r // binSupported registry m bins b r}) :
    (binJobEquiv registry m bins b r).val = jobKey registry m bins r.val := rfl

@[simp] theorem binJobEquiv_symm_key (registry : Registry) (m : ℕ) (bins : Finset ℕ)
    (b : Fin bins.card) (key : ↥(BinRevelation.pool registry m (bins.orderEmbOfFin rfl b))) :
    jobKey registry m bins ((binJobEquiv registry m bins b).symm key).val = key.val := by
  exact congrArg Subtype.val ((binJobEquiv registry m bins b).apply_symm_apply key)

def globalQuota (registry : Registry) (m : ℕ) (hm : 1 ≤ m) (bins : Finset ℕ)
    (marks : PieceId → ℝ) (b : Fin bins.card) (r : Fin (sourceKeys registry m bins).card) : ℕ :=
  PartialPool.actualQuota (pool registry m hm bins) r b (marks (jobKey registry m bins r))

theorem globalQuota_zero_outside (registry : Registry) (m : ℕ) (hm : 1 ≤ m) (bins : Finset ℕ)
    (marks : PieceId → ℝ) (b : Fin bins.card) (r : Fin (sourceKeys registry m bins).card)
    (h : ¬ binSupported registry m bins b r) : globalQuota registry m hm bins marks b r = 0 := by
  rw [globalQuota, pool_quota_eq_actual]
  exact ActualJobAllocation.jobQuota_zero_outside _ _ _ _ h

theorem binJobEquiv_quota (registry : Registry) (m : ℕ) (hm : 1 ≤ m) (bins : Finset ℕ)
    (marks : PieceId → ℝ) (b : Fin bins.card) (r : {r // binSupported registry m bins b r}) :
    BinRevelation.quota registry m (bins.orderEmbOfFin rfl b) marks
      (binJobEquiv registry m bins b r).val = globalQuota registry m hm bins marks b r.val := by
  rw [globalQuota, pool_quota_eq_actual]
  rfl

theorem globalQuota_sum_eq_occupancy (registry : Registry) (m : ℕ) (hm : 1 ≤ m)
    (bins : Finset ℕ) (marks : PieceId → ℝ) (b : Fin bins.card) :
    (∑ r, globalQuota registry m hm bins marks b r) =
      BinRevelation.occupancy registry m (bins.orderEmbOfFin rfl b) marks := by
  rw [ZeroQuotaReindexing.sum_quota_restrict (binSupported registry m bins b)
    (globalQuota registry m hm bins marks b) (globalQuota_zero_outside registry m hm bins marks b)]
  rw [JobLabelReindexing.sum_quota_relabel (binJobEquiv registry m bins b)
    (fun r => globalQuota registry m hm bins marks b r.val)
    (fun key => BinRevelation.quota registry m (bins.orderEmbOfFin rfl b) marks key.val)
    (binJobEquiv_quota registry m hm bins marks b)]
  exact Finset.sum_attach _ _

theorem globalQuota_capacity_of_good (registry : Registry) (m : ℕ) (hm : 1 ≤ m)
    (bins : Finset ℕ) (marks : PieceId → ℝ) (b : Fin bins.card)
    (hgood : BinRevelation.Good registry m (bins.orderEmbOfFin rfl b) marks) :
    (∑ r, globalQuota registry m hm bins marks b r) ≤ capacity (pool registry m hm bins) b := by
  rw [globalQuota_sum_eq_occupancy]
  have hcap := BinRevelation.capacity_of_good hgood
  have heq : (∑ key : ↥(BinRevelation.pool registry m (bins.orderEmbOfFin rfl b)),
      BinRevelation.quota registry m (bins.orderEmbOfFin rfl b) marks key.val) =
      BinRevelation.occupancy registry m (bins.orderEmbOfFin rfl b) marks := Finset.sum_attach _ _
  rw [heq] at hcap
  exact hcap

/-- The complete recoding is a bijection of permutations, for each fixed
quota outcome. It does not alter the positions or the number of main slots. -/
def labelRecode (registry : Registry) (m : ℕ) (hm : 1 ≤ m) (bins : Finset ℕ)
    (marks : PieceId → ℝ) (b : Fin bins.card)
    (hgood : BinRevelation.Good registry m (bins.orderEmbOfFin rfl b) marks) :
    Equiv.Perm (Equiv.Perm (Fin (capacity (pool registry m hm bins) b))) :=
  let q := globalQuota registry m hm bins marks b
  let supported := binSupported registry m bins b
  let hz := globalQuota_zero_outside registry m hm bins marks b
  let hc := globalQuota_capacity_of_good registry m hm bins marks b hgood
  let first := ZeroQuotaReindexing.slotPermutation supported q hz _ hc
  let hc' := ZeroQuotaReindexing.restricted_capacity supported q hz hc
  let second := JobLabelReindexing.slotPermutation (binJobEquiv registry m bins b)
    (fun r => q r.val)
    (fun key => BinRevelation.quota registry m (bins.orderEmbOfFin rfl b) marks key.val)
    (binJobEquiv_quota registry m hm bins marks b) _ hc'
  Equiv.mulLeft (first.symm * second.symm)

theorem owner_labelRecode (registry : Registry) (m : ℕ) (hm : 1 ≤ m) (bins : Finset ℕ)
    (marks : PieceId → ℝ) (b : Fin bins.card)
    (hgood : BinRevelation.Good registry m (bins.orderEmbOfFin rfl b) marks)
    (permutation : Equiv.Perm (Fin (capacity (pool registry m hm bins) b)))
    (position : Fin (capacity (pool registry m hm bins) b)) :
    (BinLabels.owner (globalQuota registry m hm bins marks b) _
      (globalQuota_capacity_of_good registry m hm bins marks b hgood)
      (labelRecode registry m hm bins marks b hgood permutation) position).map
        (jobKey registry m bins) =
    (BinLabels.owner
      (fun key : ↥(BinRevelation.pool registry m (bins.orderEmbOfFin rfl b)) =>
        BinRevelation.quota registry m (bins.orderEmbOfFin rfl b) marks key.val) _
      (BinRevelation.capacity_of_good hgood) permutation position).map Subtype.val := by
  let q := globalQuota registry m hm bins marks b
  let supported := binSupported registry m bins b
  let hz := globalQuota_zero_outside registry m hm bins marks b
  let hc := globalQuota_capacity_of_good registry m hm bins marks b hgood
  let first := ZeroQuotaReindexing.slotPermutation supported q hz _ hc
  let hc' := ZeroQuotaReindexing.restricted_capacity supported q hz hc
  let e := binJobEquiv registry m bins b
  let qa := fun key : ↥(BinRevelation.pool registry m (bins.orderEmbOfFin rfl b)) =>
    BinRevelation.quota registry m (bins.orderEmbOfFin rfl b) marks key.val
  let hq := binJobEquiv_quota registry m hm bins marks b
  let second := JobLabelReindexing.slotPermutation e (fun r => q r.val) qa hq _ hc'
  change (BinLabels.owner q _ hc ((first.symm * second.symm) * permutation) position).map _ = _
  rw [mul_assoc, ZeroQuotaReindexing.owner_reindexed supported q hz]
  rw [JobLabelReindexing.owner_reindexed e (fun r => q r.val) qa hq]
  simp only [Option.map_map]
  apply congrArg (fun f => (BinLabels.owner qa _ (BinRevelation.capacity_of_good hgood)
    permutation position).map f)
  funext key
  exact binJobEquiv_symm_key registry m bins b key

theorem labels_labelRecode (registry : Registry) (m : ℕ) (hm : 1 ≤ m) (bins : Finset ℕ)
    (marks : PieceId → ℝ) (b : Fin bins.card)
    (hgood : BinRevelation.Good registry m (bins.orderEmbOfFin rfl b) marks)
    (permutation : Equiv.Perm (Fin (capacity (pool registry m hm bins) b)))
    (position : Fin (capacity (pool registry m hm bins) b)) :
    LabelLedger.inheritedLabel
      ((BinLabels.owner (globalQuota registry m hm bins marks b) _
        (globalQuota_capacity_of_good registry m hm bins marks b hgood)
        (labelRecode registry m hm bins marks b hgood permutation) position).map
          (jobKey registry m bins)) =
      BinRevelation.labels registry m (bins.orderEmbOfFin rfl b) marks hgood permutation position := by
  exact congrArg LabelLedger.inheritedLabel
    (owner_labelRecode registry m hm bins marks b hgood permutation position)

/-- The identity is for the entire label configuration; correlations between
different positions are therefore preserved. -/
theorem sum_actual_labels_eq_global (registry : Registry) (m : ℕ) (hm : 1 ≤ m)
    (bins : Finset ℕ) (marks : PieceId → ℝ) (b : Fin bins.card)
    (hgood : BinRevelation.Good registry m (bins.orderEmbOfFin rfl b) marks)
    {Value : Type*} [AddCommMonoid Value]
    (observable : (Fin (capacity (pool registry m hm bins) b) → IndexLabel) → Value) :
    (∑ permutation, observable (BinRevelation.labels registry m (bins.orderEmbOfFin rfl b)
      marks hgood permutation)) =
    ∑ permutation, observable (fun position => LabelLedger.inheritedLabel
      ((BinLabels.owner (globalQuota registry m hm bins marks b) _
        (globalQuota_capacity_of_good registry m hm bins marks b hgood) permutation position).map
          (jobKey registry m bins))) := by
  let value := fun permutation => observable (fun position => LabelLedger.inheritedLabel
    ((BinLabels.owner (globalQuota registry m hm bins marks b) _
      (globalQuota_capacity_of_good registry m hm bins marks b hgood) permutation position).map
        (jobKey registry m bins)))
  calc
    _ = ∑ permutation, value (labelRecode registry m hm bins marks b hgood permutation) := by
      apply Finset.sum_congr rfl
      intro permutation _
      apply congrArg observable
      funext position
      exact (labels_labelRecode registry m hm bins marks b hgood permutation position).symm
    _ = _ := Equiv.sum_comp (labelRecode registry m hm bins marks b hgood) value

/-- Every bijection preserves the genuine uniform measure on a finite set. -/
theorem uniform_permutation_equiv {size : ℕ}
    (recode : Equiv.Perm (Equiv.Perm (Fin size))) :
    (PermutationConcentration.permutationLaw size).map recode =
      PermutationConcentration.permutationLaw size := by
  apply Measure.ext_of_singleton
  intro permutation
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have hpre : recode ⁻¹' {permutation} = {recode.symm permutation} := by
    ext other
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact recode.apply_eq_iff_eq_symm_apply
  rw [hpre, PermutationConcentration.permutationLaw,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp only [PMF.uniformOfFintype_apply]

theorem labelRecode_uniformLaw (registry : Registry) (m : ℕ) (hm : 1 ≤ m)
    (bins : Finset ℕ) (marks : PieceId → ℝ) (b : Fin bins.card)
    (hgood : BinRevelation.Good registry m (bins.orderEmbOfFin rfl b) marks) :
    (PermutationConcentration.permutationLaw (capacity (pool registry m hm bins) b)).map
      (labelRecode registry m hm bins marks b hgood) =
    PermutationConcentration.permutationLaw (capacity (pool registry m hm bins) b) :=
  uniform_permutation_equiv _

/-- Correct all selected bins simultaneously, retaining their actual product
law. This statement is conditional only on the fixed quota outcome. -/
theorem all_labelRecodes_uniformLaw (registry : Registry) (m : ℕ) (hm : 1 ≤ m)
    (bins : Finset ℕ) (marks : PieceId → ℝ)
    (hgood : ∀ b : Fin bins.card, BinRevelation.Good registry m (bins.orderEmbOfFin rfl b) marks) :
    (PermutationConcentration.binPermutationLaw (capacity (pool registry m hm bins))).map
      (fun permutations b => labelRecode registry m hm bins marks b (hgood b) (permutations b)) =
    PermutationConcentration.binPermutationLaw (capacity (pool registry m hm bins)) := by
  have h := Measure.pi_map_pi
    (μ := fun b => PermutationConcentration.permutationLaw (capacity (pool registry m hm bins) b))
    (fun b => (measurable_of_finite (labelRecode registry m hm bins marks b (hgood b))).aemeasurable)
  simpa only [labelRecode_uniformLaw] using h

theorem integral_actual_labels_eq_global (registry : Registry) (m : ℕ) (hm : 1 ≤ m)
    (bins : Finset ℕ) (marks : PieceId → ℝ) (b : Fin bins.card)
    (hgood : BinRevelation.Good registry m (bins.orderEmbOfFin rfl b) marks)
    (observable : (Fin (capacity (pool registry m hm bins) b) → IndexLabel) → ℝ) :
    (∫ permutation, observable (BinRevelation.labels registry m (bins.orderEmbOfFin rfl b)
      marks hgood permutation)
      ∂PermutationConcentration.permutationLaw (capacity (pool registry m hm bins) b)) =
    ∫ permutation, observable (fun position => LabelLedger.inheritedLabel
      ((BinLabels.owner (globalQuota registry m hm bins marks b) _
        (globalQuota_capacity_of_good registry m hm bins marks b hgood) permutation position).map
          (jobKey registry m bins)))
      ∂PermutationConcentration.permutationLaw (capacity (pool registry m hm bins) b) := by
  rw [PermutationConcentration.permutationLaw, BinAllocation.integral_uniform_fintype,
    BinAllocation.integral_uniform_fintype]
  exact congrArg (fun numerator : ℝ => numerator /
    (Fintype.card (Equiv.Perm (Fin (capacity (pool registry m hm bins) b))) : ℝ))
      (sum_actual_labels_eq_global registry m hm bins marks b hgood observable)

end
end TailPacking.ActualSourcePool
