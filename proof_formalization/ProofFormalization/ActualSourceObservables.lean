import ProofFormalization.ActualSourceLabels
import ProofFormalization.BinRevelationMeasurability

/-! Literal source labels with a fixed finite mark enumeration and variable
real registry data. This separation permits conditioning on discrete source
keys without conditioning on future marks or discretizing real heights. -/

namespace TailPacking.ActualSourcePool

open PackingState Scheduling FixedPoolPrincipal MeasureTheory ProtocolMeasurability
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000
local instance observablePermutationMeasurableSpace (size : ℕ) : MeasurableSpace (Equiv.Perm (Fin size)) := ⊤
local instance observablePermutationSingletonClass (size : ℕ) : MeasurableSingletonClass (Equiv.Perm (Fin size)) :=
  ⟨fun _ => trivial⟩

def markExtension (keys : Finset PieceId) (marks : Fin keys.card → ℝ) (key : PieceId) : ℝ :=
  if hkey : key ∈ keys then marks (keys.equivFin ⟨key, hkey⟩) else 0

theorem measurable_markExtension (keys : Finset PieceId) : Measurable (markExtension keys) := by
  apply measurable_pi_lambda
  intro key
  by_cases hkey : key ∈ keys
  · simpa only [markExtension, dif_pos hkey] using
      (measurable_pi_apply (keys.equivFin ⟨key, hkey⟩))
  · simpa only [markExtension, dif_neg hkey] using
      (measurable_const : Measurable (fun _ : Fin keys.card → ℝ => (0 : ℝ)))

@[simp] theorem markExtension_jobKey (registry : Registry) (m : ℕ) (bins : Finset ℕ)
    (marks : Fin (sourceKeys registry m bins).card → ℝ)
    (r : Fin (sourceKeys registry m bins).card) :
    markExtension (sourceKeys registry m bins) marks (jobKey registry m bins r) = marks r := by
  rw [markExtension, dif_pos (jobKey_mem registry m bins r)]
  congr 1
  exact (sourceKeys registry m bins).equivFin.apply_symm_apply r

def sourceCapacity (m : ℕ) (bins : Finset ℕ) (b : Fin bins.card) : ℕ :=
  Bins.binLength (Bins.binStart m (bins.orderEmbOfFin rfl b))

abbrev SourceCoordinates (keys : Finset PieceId) (m : ℕ) (bins : Finset ℕ) :=
  (Fin keys.card → ℝ) × (∀ b, Equiv.Perm (Fin (sourceCapacity m bins b)))

def literalLabel (registry : Registry) (keys : Finset PieceId) (m : ℕ) (bins : Finset ℕ)
    (source : SourceCoordinates keys m bins) (b : Fin bins.card) :
    Fin (sourceCapacity m bins b) → IndexLabel :=
  BinRevelationMeasurability.totalLabels (sourceCapacity m bins b)
    (BinRevelation.pool registry m (bins.orderEmbOfFin rfl b))
    (BinRevelation.quota registry m (bins.orderEmbOfFin rfl b) (markExtension keys source.1))
    (source.2 b)

theorem measurable_literalLabel (keys : Finset PieceId) (m : ℕ) (bins : Finset ℕ)
    (b : Fin bins.card) : Measurable
      (fun input : Registry × SourceCoordinates keys m bins =>
        literalLabel input.1 keys m bins input.2 b) := by
  have hp := BinRevelationMeasurability.measurable_pool
    (fun input : Registry × SourceCoordinates keys m bins => input.1)
    (fun _ => m) (fun _ => bins.orderEmbOfFin rfl b)
    measurable_fst measurable_const measurable_const
  have hq := BinRevelationMeasurability.measurable_quota
    (fun input : Registry × SourceCoordinates keys m bins => input.1)
    (fun _ => m) (fun _ => bins.orderEmbOfFin rfl b)
    (fun input => markExtension keys input.2.1)
    measurable_fst measurable_const measurable_const
    ((measurable_markExtension keys).comp measurable_snd.fst)
  exact (BinRevelationMeasurability.measurable_totalLabels _).comp
    (hp.prodMk (hq.prodMk ((measurable_pi_apply b).comp measurable_snd.snd)))

def labelCost (registry : Registry) (N i : ℕ) : IndexLabel → ℝ
  | .unrevealed => 0
  | .main => positionWeight N (1 / 1000) i
  | .inherited key => Jobs.fractionalLoad N (1 / (i : ℝ))
      ((registry.records key).height - 1 / ((i : ℝ) + 1))

theorem measurable_labelCost (N i : ℕ) :
    Measurable (fun input : IndexLabel × Registry => labelCost input.2 N i input.1) := by
  apply measurable_from_prod_countable_right
  intro label
  cases label with
  | unrevealed => exact measurable_const
  | main => exact measurable_const
  | inherited key =>
    exact (Jobs.measurable_fractionalLoad N).comp
      (measurable_const.prodMk ((measurable_job_height.comp
        ((measurable_pi_apply key).comp measurable_registry_records)).sub_const _))

def literalOutput (registry : Registry) (keys : Finset PieceId) (m : ℕ) (bins : Finset ℕ)
    (N : ℕ) (source : SourceCoordinates keys m bins) : ℝ :=
  ∑ b, ∑ position : Fin (sourceCapacity m bins b),
    labelCost registry N (Bins.binStart m (bins.orderEmbOfFin rfl b) + position.val)
      (literalLabel registry keys m bins source b position)

theorem measurable_literalOutput (keys : Finset PieceId) (m : ℕ) (bins : Finset ℕ) (N : ℕ) :
    Measurable (fun input : Registry × SourceCoordinates keys m bins =>
      literalOutput input.1 keys m bins N input.2) := by
  apply Finset.measurable_sum
  intro b _
  apply Finset.measurable_sum
  intro position _
  exact (measurable_labelCost N _).comp
    (((measurable_pi_apply position).comp (measurable_literalLabel keys m bins b)).prodMk measurable_fst)

def literalOverflow (registry : Registry) (keys : Finset PieceId) (m : ℕ) (bins : Finset ℕ)
    (marks : Fin keys.card → ℝ) : Prop :=
  ∃ b : Fin bins.card, (9 / 10 : ℝ) * sourceCapacity m bins b ≤
    BinRevelation.occupancy registry m (bins.orderEmbOfFin rfl b) (markExtension keys marks)

theorem measurableSet_literalOverflow (keys : Finset PieceId) (m : ℕ) (bins : Finset ℕ) :
    MeasurableSet {input : Registry × (Fin keys.card → ℝ) |
      literalOverflow input.1 keys m bins input.2} := by
  simp only [literalOverflow, Set.setOf_exists]
  apply MeasurableSet.iUnion
  intro b
  apply measurableSet_le measurable_const
  exact (Measurable.of_discrete : Measurable (fun n : ℕ => (n : ℝ))).comp
    (BinRevelationMeasurability.measurable_occupancy
    (fun input : Registry × (Fin keys.card → ℝ) => input.1)
    (fun _ => m) (fun _ => bins.orderEmbOfFin rfl b)
    (fun input => markExtension keys input.2)
    measurable_fst measurable_const measurable_const
    ((measurable_markExtension keys).comp measurable_snd))

def literalBad (registry : Registry) (keys : Finset PieceId) (m : ℕ) (bins : Finset ℕ)
    (N : ℕ) : Set (SourceCoordinates keys m bins) :=
  {source | literalOverflow registry keys m bins source.1 ∨
    (83 / 100 : ℝ) ≤ literalOutput registry keys m bins N source}

theorem measurableSet_literalBad (keys : Finset PieceId) (m : ℕ) (bins : Finset ℕ) (N : ℕ) :
    MeasurableSet {input : Registry × SourceCoordinates keys m bins |
      input.2 ∈ literalBad input.1 keys m bins N} :=
  ((measurableSet_literalOverflow keys m bins).preimage
    (measurable_fst.prodMk measurable_snd.fst)).union
      (measurableSet_le measurable_const (measurable_literalOutput keys m bins N))

theorem literalOverflow_eq_pool (registry : Registry) (m : ℕ) (hm : 1 ≤ m) (bins : Finset ℕ)
    (marks : Fin (sourceKeys registry m bins).card → ℝ) :
    literalOverflow registry (sourceKeys registry m bins) m bins marks ↔
      PartialPool.binOverflow (pool registry m hm bins) marks := by
  unfold literalOverflow PartialPool.binOverflow
  apply exists_congr
  intro b
  have heq := globalQuota_sum_eq_occupancy registry m hm bins
    (markExtension (sourceKeys registry m bins) marks) b
  simp only [globalQuota, markExtension_jobKey] at heq
  rw [← heq, Nat.cast_sum]
  rfl

theorem good_of_no_pool_overflow (registry : Registry) (m : ℕ) (hm : 1 ≤ m) (bins : Finset ℕ)
    (marks : Fin (sourceKeys registry m bins).card → ℝ)
    (h : ¬ PartialPool.binOverflow (pool registry m hm bins) marks) :
    ∀ b : Fin bins.card, BinRevelation.Good registry m (bins.orderEmbOfFin rfl b)
      (markExtension (sourceKeys registry m bins) marks) := by
  have hactual := (literalOverflow_eq_pool registry m hm bins marks).not.mpr h
  intro b
  exact (not_le.mp (fun hb => hactual ⟨b, hb⟩)).le

theorem validQuotas_of_good (registry : Registry) (m : ℕ) (hm : 1 ≤ m) (bins : Finset ℕ)
    (marks : Fin (sourceKeys registry m bins).card → ℝ)
    (hgood : ∀ b : Fin bins.card, BinRevelation.Good registry m (bins.orderEmbOfFin rfl b)
      (markExtension (sourceKeys registry m bins) marks)) :
    PartialPool.QuotaValid (pool registry m hm bins) marks := by
  intro b
  have h := globalQuota_capacity_of_good registry m hm bins
    (markExtension (sourceKeys registry m bins) marks) b (hgood b)
  simpa only [globalQuota, markExtension_jobKey] using h

theorem labelCost_global_owner (registry : Registry) (m : ℕ) (hm : 1 ≤ m)
    (bins : Finset ℕ) (N : ℕ) (marks : Fin (sourceKeys registry m bins).card → ℝ)
    (hvalid : PartialPool.QuotaValid (pool registry m hm bins) marks) (b : Fin bins.card)
    (permutation : Equiv.Perm (Fin (sourceCapacity m bins b))) (position : Fin (sourceCapacity m bins b)) :
    labelCost registry N (Bins.binStart m (bins.orderEmbOfFin rfl b) + position.val)
      (LabelLedger.inheritedLabel ((BinLabels.owner
        (fun r => PartialPool.actualQuota (pool registry m hm bins) r b (marks r)) _
        (hvalid b) permutation position).map (jobKey registry m bins))) =
    FixedPoolAverages.numberedCost
      (fun r => PartialPool.actualQuota (pool registry m hm bins) r b (marks r)) _ (hvalid b)
      (fun r => load (pool registry m hm bins) N r b)
      (weight (pool registry m hm bins) N (1 / 1000) b) position (permutation position) := by
  unfold FixedPoolAverages.numberedCost BinLabels.owner
  cases hc : BinAllocation.slotEquiv
    (fun r => PartialPool.actualQuota (pool registry m hm bins) r b (marks r)) _ (hvalid b)
      (permutation position) with
  | inl copy =>
    simp only [FixedPoolAverages.copyCost,
      BinLabels.copyOwner, Option.map_some, LabelLedger.inheritedLabel, labelCost]
    rw [load, pool_height]
    rfl
  | inr copy =>
    simp only [FixedPoolAverages.copyCost,
      BinLabels.copyOwner, Option.map_none, LabelLedger.inheritedLabel, labelCost]
    rfl

/-- The literal output equals the checked global-pool observable under the
measure-preserving correction of all bin permutations. -/
theorem literalOutput_eq_recoded_pool (registry : Registry) (m : ℕ) (hm : 1 ≤ m)
    (bins : Finset ℕ) (N : ℕ) (marks : Fin (sourceKeys registry m bins).card → ℝ)
    (hgood : ∀ b : Fin bins.card, BinRevelation.Good registry m (bins.orderEmbOfFin rfl b)
      (markExtension (sourceKeys registry m bins) marks))
    (permutations : ∀ b, Equiv.Perm (Fin (sourceCapacity m bins b))) :
    literalOutput registry (sourceKeys registry m bins) m bins N (marks, permutations) =
      PartialPool.permutedLoad (pool registry m hm bins) N marks
        (validQuotas_of_good registry m hm bins marks hgood)
        (fun b => labelRecode registry m hm bins (markExtension (sourceKeys registry m bins) marks)
          b (hgood b) (permutations b)) := by
  unfold literalOutput PartialPool.permutedLoad
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro position _
  have heq : literalLabel registry (sourceKeys registry m bins) m bins (marks, permutations) b =
      BinRevelation.labels registry m (bins.orderEmbOfFin rfl b)
        (markExtension (sourceKeys registry m bins) marks) (hgood b) (permutations b) :=
    (BinRevelationMeasurability.labels_eq_totalLabels _ _ _ _ _ _).symm
  rw [heq, ← labels_labelRecode registry m hm bins
    (markExtension (sourceKeys registry m bins) marks) b (hgood b)]
  have hquota : globalQuota registry m hm bins (markExtension (sourceKeys registry m bins) marks) b =
      fun r => PartialPool.actualQuota (pool registry m hm bins) r b (marks r) := by
    funext r
    simp only [globalQuota, markExtension_jobKey]
  simp only [hquota]
  exact labelCost_global_owner registry m hm bins N marks
    (validQuotas_of_good registry m hm bins marks hgood) b _ position

theorem literal_bad_section_measure_eq (registry : Registry) (m : ℕ) (hm : 1 ≤ m)
    (bins : Finset ℕ) (N : ℕ) (marks : Fin (sourceKeys registry m bins).card → ℝ) :
    PermutationConcentration.binPermutationLaw (sourceCapacity m bins)
      {permutations | (marks, permutations) ∈
        literalBad registry (sourceKeys registry m bins) m bins N} =
    PermutationConcentration.binPermutationLaw (sourceCapacity m bins)
      {permutations | (marks, permutations) ∈
        PartialPool.sourceAllocationBad (pool registry m hm bins) N} := by
  by_cases hover : PartialPool.binOverflow (pool registry m hm bins) marks
  · have hactual := (literalOverflow_eq_pool registry m hm bins marks).mpr hover
    congr 1
    ext permutations
    change (literalOverflow registry (sourceKeys registry m bins) m bins marks ∨ _) ↔
      (PartialPool.binOverflow (pool registry m hm bins) marks ∨ _)
    simp only [hover, hactual, true_or]
  have hgood := good_of_no_pool_overflow registry m hm bins marks hover
  have hvalid := validQuotas_of_good registry m hm bins marks hgood
  let recode := fun (permutations : ∀ b, Equiv.Perm (Fin (sourceCapacity m bins b))) b =>
    labelRecode registry m hm bins (markExtension (sourceKeys registry m bins) marks)
      b (hgood b) (permutations b)
  have heq : {permutations | (marks, permutations) ∈
      literalBad registry (sourceKeys registry m bins) m bins N} =
      recode ⁻¹' {permutations | (marks, permutations) ∈
        PartialPool.sourceAllocationBad (pool registry m hm bins) N} := by
    ext permutations
    simp only [literalBad, PartialPool.sourceAllocationBad, Set.mem_setOf_eq, Set.mem_preimage,
      literalOverflow_eq_pool registry m hm bins, hover, false_or]
    rw [PartialPool.totalPermutedLoad, dif_pos hvalid,
      literalOutput_eq_recoded_pool registry m hm bins N marks hgood]
  rw [heq, ← Measure.map_apply (measurable_of_finite recode)
    ((Set.to_countable _).measurableSet)]
  have hlaw := all_labelRecodes_uniformLaw registry m hm bins
    (markExtension (sourceKeys registry m bins) marks) hgood
  rw [show (PermutationConcentration.binPermutationLaw (sourceCapacity m bins)).map recode =
      PermutationConcentration.binPermutationLaw (sourceCapacity m bins) from hlaw]
  rfl

/-- Fubini retains the quota dependence of the slot correction. We do not
claim that this correction is independent of the quotas. -/
theorem literal_bad_measure_eq_pool (registry : Registry) (m : ℕ) (hm : 1 ≤ m)
    (bins : Finset ℕ) (N : ℕ) :
    sourceLaw (pool registry m hm bins) (literalBad registry (sourceKeys registry m bins) m bins N) =
      sourceLaw (pool registry m hm bins)
        (PartialPool.sourceAllocationBad (pool registry m hm bins) N) := by
  have hliteral : MeasurableSet (literalBad registry (sourceKeys registry m bins) m bins N) :=
    (measurableSet_literalBad (sourceKeys registry m bins) m bins N).preimage
      (f := fun source : SourceCoordinates (sourceKeys registry m bins) m bins => (registry, source))
      (measurable_const.prodMk measurable_id)
  have hglobal := PartialPool.measurableSet_sourceAllocationBad (pool registry m hm bins) N
  exact (Measure.prod_apply
    (μ := Concentration.uniformMarks (sourceKeys registry m bins).card)
    (ν := PermutationConcentration.binPermutationLaw (sourceCapacity m bins)) hliteral).trans
    ((lintegral_congr (fun marks => literal_bad_section_measure_eq registry m hm bins N marks)).trans
      (Measure.prod_apply
        (μ := Concentration.uniformMarks (sourceKeys registry m bins).card)
        (ν := PermutationConcentration.binPermutationLaw (sourceCapacity m bins)) hglobal).symm)

/-- The complete capacity/quota/permutation bound now concerns the actual
per-bin job enumeration, including partial-window boundary jobs. -/
theorem eventually_literal_source_tail (C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∃ N₀ : ℕ, ∃ S₀ : ℝ, ∀ N ≥ N₀, ∀ (registry : Registry) (m : ℕ) (hm : 1 ≤ m),
      ∀ bins comparison : Finset ℕ,
      PartialPool.Valid (pool registry m hm bins) N S₀ C K comparison →
      (sourceLaw (pool registry m hm bins)).real
        (literalBad registry (sourceKeys registry m bins) m bins N) ≤
      3 * Real.exp (-PartialPool.fullPoolRate C * (N : ℝ) ^ (7 / 50 : ℝ)) := by
  obtain ⟨N₀, S₀, htail⟩ := PartialPool.eventually_source_allocation_tail C K hC hK
  refine ⟨N₀, S₀, ?_⟩
  intro N hN registry m hm bins comparison hvalid
  rw [Measure.real, literal_bad_measure_eq_pool]
  exact htail N hN _ _ (pool registry m hm bins) comparison hvalid

end
end TailPacking.ActualSourcePool
