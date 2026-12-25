import ProofFormalization.ActualSourceObservables
import ProofFormalization.RuntimeCachedLabels

/-! The source coordinates are the actual business marks. The program's
normalization agrees almost surely with the raw uniform product coordinates,
simultaneously for every coordinate and therefore for adaptive source pools. -/
namespace TailPacking.ActualSourcePool

open Set PackingState Scheduling FixedPoolPrincipal MeasureTheory ConstructionRuntime
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000
local instance samplingPermutationMeasurableSpace (size : ℕ) : MeasurableSpace (Equiv.Perm (Fin size)) := ⊤

theorem sample_unitMark_ae :
    ∀ᵐ sample ∂AdaptiveQueries.sampleLaw, ∀ key : ℕ, unitMark (sample key) = sample key := by
  rw [ae_all_iff]
  intro key
  have hp : MeasurePreserving (fun sample : AdaptiveQueries.Sample => sample key)
      AdaptiveQueries.sampleLaw AdaptiveQueries.uniformLaw :=
    ⟨measurable_pi_apply key, AdaptiveQueries.coordinateLaw key⟩
  have hu : ∀ᵐ mark ∂AdaptiveQueries.uniformLaw, mark ∈ Ico (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ico
  exact (hp.quasiMeasurePreserving.ae hu).mono (fun sample h => unitMark_eq_of_mem h)

def actualSource (registry : Registry) (m : ℕ) (bins : Finset ℕ)
    (sample : AdaptiveQueries.Sample) : SourceCoordinates (sourceKeys registry m bins) m bins :=
  PoolSampling.sourceRandomness (QueryMachine.businessKey ∘ keys registry m bins)
    (sourceCapacity m bins) sample

theorem actualSource_mark (registry : Registry) (m : ℕ) (bins : Finset ℕ)
    (sample : AdaptiveQueries.Sample) (hunit : ∀ key, unitMark (sample key) = sample key)
    (r : Fin (sourceKeys registry m bins).card) :
    (actualSource registry m bins sample).1 r = sampleQuotaMark sample (jobKey registry m bins r) := by
  exact (hunit (QueryMachine.businessKey (RuntimeKeys.quota (jobKey registry m bins r)))).symm

theorem actualSource_permutation (registry : Registry) (m : ℕ) (bins : Finset ℕ)
    (sample : AdaptiveQueries.Sample) (hunit : ∀ key, unitMark (sample key) = sample key)
    (b : Fin bins.card) :
    (actualSource registry m bins sample).2 b = sampleBinPermutation m (bins.orderEmbOfFin rfl b) sample := by
  change FiniteSampling.samplePermutation _ (sample _) = FiniteSampling.samplePermutation _ (unitMark (sample _))
  rw [hunit]
  rfl

theorem actualSource_extension (registry : Registry) (m : ℕ) (bins : Finset ℕ)
    (sample : AdaptiveQueries.Sample) (hunit : ∀ key, unitMark (sample key) = sample key)
    (key : PieceId) (hkey : key ∈ sourceKeys registry m bins) :
    markExtension (sourceKeys registry m bins) (actualSource registry m bins sample).1 key =
      sampleQuotaMark sample key := by
  let r := (sourceKeys registry m bins).equivFin ⟨key, hkey⟩
  have heq : jobKey registry m bins r = key := by
    simp only [jobKey, r, Equiv.symm_apply_apply]
  rw [← heq, markExtension_jobKey]
  exact actualSource_mark registry m bins sample hunit r

theorem actualSource_bin_quota (registry : Registry) (m : ℕ) (bins : Finset ℕ)
    (sample : AdaptiveQueries.Sample) (hunit : ∀ key, unitMark (sample key) = sample key)
    (b : Fin bins.card) (key : PieceId)
    (hkey : key ∈ BinRevelation.pool registry m (bins.orderEmbOfFin rfl b)) :
    BinRevelation.quota registry m (bins.orderEmbOfFin rfl b)
      (markExtension (sourceKeys registry m bins) (actualSource registry m bins sample).1) key =
    BinRevelation.quota registry m (bins.orderEmbOfFin rfl b) (sampleQuotaMark sample) key := by
  have hsource := ((mem_binPool_iff registry m bins _ (bins.orderEmbOfFin_mem rfl b) key).mp hkey).1
  unfold BinRevelation.quota
  rw [actualSource_extension registry m bins sample hunit key hsource]

theorem actualSource_bin_good (registry : Registry) (m : ℕ) (bins : Finset ℕ)
    (sample : AdaptiveQueries.Sample) (hunit : ∀ key, unitMark (sample key) = sample key)
    (b : Fin bins.card) :
    BinRevelation.Good registry m (bins.orderEmbOfFin rfl b)
      (markExtension (sourceKeys registry m bins) (actualSource registry m bins sample).1) ↔
    BinRevelation.Good registry m (bins.orderEmbOfFin rfl b) (sampleQuotaMark sample) :=
  BinRevelation.good_congr m _ _ _ rfl (actualSource_bin_quota registry m bins sample hunit b)

theorem literalLabel_actualSource (registry : Registry) (m : ℕ) (bins : Finset ℕ)
    (sample : AdaptiveQueries.Sample) (hunit : ∀ key, unitMark (sample key) = sample key)
    (b : Fin bins.card)
    (hgood : BinRevelation.Good registry m (bins.orderEmbOfFin rfl b) (sampleQuotaMark sample))
    (position : Fin (sourceCapacity m bins b)) :
    literalLabel registry (sourceKeys registry m bins) m bins (actualSource registry m bins sample) b position =
    BinRevelation.labels registry m (bins.orderEmbOfFin rfl b) (sampleQuotaMark sample) hgood
      (sampleBinPermutation m (bins.orderEmbOfFin rfl b) sample) position := by
  have hg := (actualSource_bin_good registry m bins sample hunit b).mpr hgood
  have hlabels := BinRevelation.labels_congr m (bins.orderEmbOfFin rfl b)
    (markExtension (sourceKeys registry m bins) (actualSource registry m bins sample).1)
    (sampleQuotaMark sample) rfl (actualSource_bin_quota registry m bins sample hunit b) hg hgood
    ((actualSource registry m bins sample).2 b) position
  have htotal : literalLabel registry (sourceKeys registry m bins) m bins
      (actualSource registry m bins sample) b position =
      BinRevelation.labels registry m (bins.orderEmbOfFin rfl b)
        (markExtension (sourceKeys registry m bins) (actualSource registry m bins sample).1) hg
        ((actualSource registry m bins sample).2 b) position :=
    congrArg (fun labels => labels position)
      (BinRevelationMeasurability.labels_eq_totalLabels registry m _ _ hg _).symm
  have h := htotal.trans hlabels
  rwa [actualSource_permutation registry m bins sample hunit b] at h

/-- The normalization exception is one null set independent of all the
real registry data, all source choices, and all selected bins. -/
theorem literalLabel_actualSource_ae :
    ∀ᵐ sample ∂AdaptiveQueries.sampleLaw, ∀ (registry : Registry) (m : ℕ) (bins : Finset ℕ)
      (b : Fin bins.card)
      (hgood : BinRevelation.Good registry m (bins.orderEmbOfFin rfl b) (sampleQuotaMark sample))
      (position : Fin (sourceCapacity m bins b)),
    literalLabel registry (sourceKeys registry m bins) m bins (actualSource registry m bins sample) b position =
    BinRevelation.labels registry m (bins.orderEmbOfFin rfl b) (sampleQuotaMark sample) hgood
      (sampleBinPermutation m (bins.orderEmbOfFin rfl b) sample) position := by
  filter_upwards [sample_unitMark_ae] with sample hunit
  exact fun registry m bins b hgood position => literalLabel_actualSource registry m bins sample hunit b hgood position

end
end TailPacking.ActualSourcePool
