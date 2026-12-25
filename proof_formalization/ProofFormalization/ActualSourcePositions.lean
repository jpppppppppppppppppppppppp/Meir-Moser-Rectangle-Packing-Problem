import ProofFormalization.ActualSourceSampling
import ProofFormalization.RuntimeSourceCachedLabels

/-! Interpret the completed source labels on natural-number positions. Only
actually certified positions are compared with the runtime's provisional labels. -/
namespace TailPacking.ActualSourcePool

open Set PackingState Scheduling FixedPoolPrincipal MeasureTheory ConstructionRuntime
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000

def literalPositionLabel (registry : Registry) (keys : Finset PieceId) (m : ℕ) (hm : 1 ≤ m)
    (bins : Finset ℕ) (source : SourceCoordinates keys m bins) : ℕ → IndexLabel :=
  Function.extend (numbering (pool registry m hm bins))
    (fun x => literalLabel registry keys m bins source x.1 x.2) (fun _ => .unrevealed)

theorem literalPositionLabel_at_slot (registry : Registry) (keys : Finset PieceId)
    (m : ℕ) (hm : 1 ≤ m) (bins : Finset ℕ) (source : SourceCoordinates keys m bins)
    (b : Fin bins.card) (position : Fin (sourceCapacity m bins b)) :
    literalPositionLabel registry keys m hm bins source
      (Bins.binStart m (bins.orderEmbOfFin rfl b) + position.val) =
      literalLabel registry keys m bins source b position :=
  (numbering (pool registry m hm bins)).injective.extend_apply _ _ ⟨b, position⟩

theorem literalOutput_eq_sum_positions (registry : Registry) (keys : Finset PieceId)
    (m : ℕ) (hm : 1 ≤ m) (bins : Finset ℕ) (N : ℕ) (source : SourceCoordinates keys m bins) :
    literalOutput registry keys m bins N source =
      ∑ i ∈ positions (pool registry m hm bins),
        labelCost registry N i (literalPositionLabel registry keys m hm bins source i) := by
  rw [positions, Finset.sum_map, Fintype.sum_sigma]
  unfold literalOutput
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro position _
  exact congrArg (labelCost registry N _)
    (literalPositionLabel_at_slot registry keys m hm bins source b position).symm

theorem labelCost_nonneg (registry : Registry) (N i : ℕ) (label : IndexLabel) :
    0 ≤ labelCost registry N i label := by
  cases label with
  | unrevealed => exact le_rfl
  | main => unfold labelCost positionWeight; positivity
  | inherited key => exact Jobs.fractionalLoad_nonneg _ _ _

/-- A selected subset of certified positions suffices. Unread or bad bins
are not replaced by their provisional main labels in this comparison. -/
theorem sum_certified_cost_le_literalOutput (registry : Registry) (keys : Finset PieceId)
    (m : ℕ) (hm : 1 ≤ m) (bins certified : Finset ℕ) (N : ℕ)
    (source : SourceCoordinates keys m bins) (labels : ℕ → IndexLabel)
    (hlabels : ∀ i ∈ positions (pool registry m hm bins), i ∈ certified →
      labels i = literalPositionLabel registry keys m hm bins source i) :
    (∑ i ∈ positions (pool registry m hm bins),
      if i ∈ certified then labelCost registry N i (labels i) else 0) ≤
        literalOutput registry keys m bins N source := by
  rw [literalOutput_eq_sum_positions registry keys m hm bins N source]
  apply Finset.sum_le_sum
  intro i hi
  split_ifs with hcertified
  · rw [hlabels i hi hcertified]
  · exact labelCost_nonneg registry N i _

/-- At every good cached source slot, the actual runtime label equals the
literal source sample. The one null exception is uniform over all run parameters. -/
theorem eventually_cached_source_literal_labels (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ᵐ sample ∂AdaptiveQueries.sampleLaw,
      ∀ m ≥ m₀, ∀ (hm : 1 ≤ m) (horizon first last N : ℕ),
      first ≤ last → (1000 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ) →
      (run m horizon first sample).physical.cursor = PrincipalLedger.physicalFreezeIndex m N →
      let bins := workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))
      let registry := (run m horizon first sample).physical.registry
      ∀ b : Fin bins.card,
      bins.orderEmbOfFin rfl b ∈ (run m horizon last sample).cached →
      (run m horizon last sample).bad (bins.orderEmbOfFin rfl b) = none →
      ∀ position : Fin (sourceCapacity m bins b),
      (run m horizon last sample).physical.labels (Bins.binStart m (bins.orderEmbOfFin rfl b) + position.val) =
      literalPositionLabel registry (sourceKeys registry m bins) m hm bins (actualSource registry m bins sample)
        (Bins.binStart m (bins.orderEmbOfFin rfl b) + position.val) := by
  obtain ⟨m₀, hm₀, hcached⟩ := eventually_source_cached_labels a ha haUpper
  refine ⟨m₀, hm₀, ?_⟩
  filter_upwards [sample_unitMark_ae] with sample hunit
  intro m hm hm1 horizon first last N horder hS hfreeze
  dsimp only
  intro b hbin hgood position
  obtain ⟨hg, hlabels⟩ := hcached m hm horizon first last N sample horder hS hfreeze _
    ((workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))).orderEmbOfFin_mem rfl b) hbin hgood
  rw [literalPositionLabel_at_slot]
  exact (hlabels position).trans
    (literalLabel_actualSource _ m _ sample hunit b hg position).symm

theorem cached_index_bin {m : ℕ} (hm : 1 ≤ m) (bins cached : Finset ℕ)
    (b : Fin bins.card) (position : Fin (sourceCapacity m bins b))
    (hcached : Bins.binStart m (bins.orderEmbOfFin rfl b) + position.val ∈
      LabelLedger.cachedPositions m cached) : bins.orderEmbOfFin rfl b ∈ cached := by
  obtain ⟨other, hother, hindex⟩ := LabelLedger.mem_cachedPositions.mp hcached
  have hthis : Bins.binStart m (bins.orderEmbOfFin rfl b) + position.val ∈
      LabelLedger.indices m (bins.orderEmbOfFin rfl b) := by
    change _ ∈ Finset.Ico _ _
    rw [Finset.mem_Ico, Bins.binStart]
    have hpos := position.isLt
    change position.val < Bins.binLength (Bins.binStart m (bins.orderEmbOfFin rfl b)) at hpos
    omega
  have heq : bins.orderEmbOfFin rfl b = other := by
    by_contra hne
    exact Finset.disjoint_left.mp (LabelLedger.indices_disjoint m hm hne) hthis hindex
  exact heq.symm ▸ hother

theorem sum_cached_cost_le_literalOutput (registry : Registry) (keys : Finset PieceId)
    (m : ℕ) (hm : 1 ≤ m) (bins cached : Finset ℕ) (N : ℕ)
    (source : SourceCoordinates keys m bins) (labels : ℕ → IndexLabel)
    (hslots : ∀ b : Fin bins.card, bins.orderEmbOfFin rfl b ∈ cached →
      ∀ position : Fin (sourceCapacity m bins b),
      labels (Bins.binStart m (bins.orderEmbOfFin rfl b) + position.val) =
      literalPositionLabel registry keys m hm bins source
        (Bins.binStart m (bins.orderEmbOfFin rfl b) + position.val)) :
    (∑ i ∈ positions (pool registry m hm bins),
      if i ∈ LabelLedger.cachedPositions m cached then labelCost registry N i (labels i) else 0) ≤
      literalOutput registry keys m bins N source := by
  apply sum_certified_cost_le_literalOutput
  intro i hi hcached
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hi
  exact hslots x.1 (cached_index_bin hm bins cached x.1 x.2 hcached) x.2

/-- Comparison with the actual runtime ledger uses only already certified
source bins. The future labels of all remaining positions contribute a
nonnegative amount and need not have been queried. -/
theorem eventually_actual_cached_cost_bound (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ᵐ sample ∂AdaptiveQueries.sampleLaw,
      ∀ m ≥ m₀, ∀ (hm : 1 ≤ m) (horizon first last N : ℕ),
      first ≤ last → (1000 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ) →
      (run m horizon first sample).physical.cursor = PrincipalLedger.physicalFreezeIndex m N →
      let bins := workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))
      let registry := (run m horizon first sample).physical.registry
      (∀ bin ∈ bins, bin ∈ (run m horizon last sample).cached →
        (run m horizon last sample).bad bin = none) →
      (∑ i ∈ positions (pool registry m hm bins),
        if i ∈ LabelLedger.cachedPositions m (run m horizon last sample).cached then
          labelCost registry N i ((run m horizon last sample).physical.labels i) else 0) ≤
        literalOutput registry (sourceKeys registry m bins) m bins N (actualSource registry m bins sample) := by
  obtain ⟨m₀, hm₀, hlabels⟩ := eventually_cached_source_literal_labels a ha haUpper
  refine ⟨m₀, hm₀, ?_⟩
  filter_upwards [hlabels] with sample hs
  intro m hm hm1 horizon first last N horder hS hfreeze
  dsimp only
  intro hgood
  apply sum_cached_cost_le_literalOutput
  intro b hcached position
  exact hs m hm hm1 horizon first last N horder hS hfreeze b hcached
    (hgood _ ((workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))).orderEmbOfFin_mem rfl b) hcached) position

end
end TailPacking.ActualSourcePool
