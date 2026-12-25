import ProofFormalization.RuntimeInheritedSources
import ProofFormalization.RuntimeInheritedCost
import ProofFormalization.RuntimeMainLabels
import ProofFormalization.ActualSourceObservables

/-! Actual row costs are bounded by a single frozen-source label observable.
Only labels of positions genuinely used by the execution must agree; untouched
positions may have arbitrary labels. -/
namespace TailPacking.RuntimeInherited

open Set PackingState Scheduling ConstructionRuntime RuntimeGeometry PrincipalLedger RuntimeMain
open ActualSourcePool FixedPoolPrincipal
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000

def inheritedLabelCost (registry : Registry) (N index : ℕ) : IndexLabel → ℝ
  | .inherited key => Jobs.fractionalLoad N (1 / (index : ℝ))
      ((registry.records key).height - 1 / ((index : ℝ) + 1))
  | _ => 0

def mainLabelCost (N index : ℕ) : IndexLabel → ℝ
  | .main => positionWeight N (1 / 1000) index
  | _ => 0

theorem inheritedLabelCost_nonneg (registry : Registry) (N index : ℕ) (label : IndexLabel) :
    0 ≤ inheritedLabelCost registry N index label := by
  cases label <;> first | exact Jobs.fractionalLoad_nonneg _ _ _ | exact le_rfl

theorem mainLabelCost_nonneg (N index : ℕ) (label : IndexLabel) :
    0 ≤ mainLabelCost N index label := by
  cases label <;> first | exact positionWeight_nonneg _ _ _ (by norm_num) | exact le_rfl

theorem labelCost_split (registry : Registry) (N index : ℕ) (label : IndexLabel) :
    labelCost registry N index label =
      inheritedLabelCost registry N index label + mainLabelCost N index label := by
  cases label <;> simp [labelCost, inheritedLabelCost, mainLabelCost]

def supportedInheritedCost (registry : Registry) (N : ℕ) (positions : Finset ℕ)
    (labels : ℕ → IndexLabel) (index : ℕ) : ℝ :=
  if index ∈ positions then inheritedLabelCost registry N index (labels index) else 0

theorem supportedInheritedCost_nonneg (registry : Registry) (N : ℕ) (positions : Finset ℕ)
    (labels : ℕ → IndexLabel) (index : ℕ) :
    0 ≤ supportedInheritedCost registry N positions labels index := by
  unfold supportedInheritedCost
  split
  · exact inheritedLabelCost_nonneg _ _ _ _
  · exact le_rfl

theorem positive_member_load {entry : Entry} {N index : ℕ} (hindex : index ∈ entry.members)
    (hpositive : 0 < Jobs.fractionalLoad N (1 / (index : ℝ))
      (entry.height - 1 / ((index : ℝ) + 1))) : 0 < entry.load N := by
  change 0 < ∑ i ∈ entry.members, Jobs.fractionalLoad N (1 / (i : ℝ))
    (entry.height - 1 / ((i : ℝ) + 1))
  exact hpositive.trans_le (Finset.single_le_sum
    (fun (i : ℕ) _ => Jobs.fractionalLoad_nonneg N (1 / (i : ℝ)) (entry.height - 1 / ((i : ℝ) + 1))) hindex)

/-- A genuinely positive row member has its actual gap height in the frozen
record and its source index inside the concrete finite working region. -/
theorem positive_member_frozen_cost {m : ℕ} (hm : 1 ≤ m)
    (horizon first last : ℕ) (sample : AdaptiveQueries.Sample) (horder : first ≤ last)
    (N : ℕ) (hS : (1000 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ))
    (hfreeze : (run m horizon first sample).physical.cursor = physicalFreezeIndex m N)
    (hvalid : (run m horizon last sample).physical.registry.AllValid)
    (hearly : (run m horizon last sample).physical.registry.CreationEarly)
    (entry : Entry) (key : PieceId) (hdata : EntryData m (run m horizon last sample) entry key)
    (index : ℕ) (hmember : index ∈ entry.members)
    (hpositive : 0 < Jobs.fractionalLoad N (1 / (index : ℝ))
      (entry.height - 1 / ((index : ℝ) + 1))) (labels : ℕ → IndexLabel)
    (hlabel : labels index = .inherited key) :
    Jobs.fractionalLoad N (1 / (index : ℝ)) (entry.height - 1 / ((index : ℝ) + 1)) =
      supportedInheritedCost (run m horizon first sample).physical.registry N
        (regionPositions m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))) labels index := by
  have hsource := hdata.positive_member_source hm hvalid N index hmember hpositive
  have hfrozen := positive_entry_frozen_source hm horizon first last sample horder N hS hfreeze
    hvalid hearly entry key hdata (positive_member_load hmember hpositive)
  simp only [supportedInheritedCost, if_pos hsource.2, hlabel, inheritedLabelCost, hfrozen.2]

/-- Actual main queries are charged only at their used positions. Agreement on
unused positions is not required and no future-success hypothesis appears. -/
theorem usedWeight_le_mainLabelCost (m horizon N time : ℕ) (positions : Finset ℕ)
    (sample : AdaptiveQueries.Sample) (labels : ℕ → IndexLabel)
    (hmain : ∀ index ∈ usedPositions m horizon N time positions sample, labels index = .main) :
    usedWeight m horizon N time positions sample ≤
      ∑ index ∈ positions, mainLabelCost N index (labels index) := by
  calc
    _ = ∑ index ∈ usedPositions m horizon N time positions sample,
        mainLabelCost N index (labels index) := by
      apply Finset.sum_congr rfl
      intro index hindex
      simp only [hmain index hindex, mainLabelCost]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (usedPositions_subset m horizon N time positions sample)
      (fun index _ _ => mainLabelCost_nonneg _ _ _)

/-- The source-label comparison is local: only positive inherited members and
used main-query members need labels supplied by the fixed source experiment. -/
theorem source_cost_comparison {m : ℕ} (hm : 1 ≤ m)
    (horizon time first last : ℕ) (sample : AdaptiveQueries.Sample) (horder : first ≤ last)
    (N : ℕ) (hS : (1000 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ))
    (hfreeze : (run m horizon first sample).physical.cursor = physicalFreezeIndex m N)
    (hvalid : (run m horizon last sample).physical.registry.AllValid)
    (hearly : (run m horizon last sample).physical.registry.CreationEarly)
    (entries : List Entry) (trace : Trace m (run m horizon time sample).physical entries)
    (hdata : ∀ entry ∈ entries, ∀ key, entry.parent = some key → EntryData m (run m horizon last sample) entry key)
    (labels : ℕ → IndexLabel)
    (hinherited : ∀ entry ∈ entries, ∀ key, entry.parent = some key → ∀ index ∈ entry.members,
      0 < Jobs.fractionalLoad N (1 / (index : ℝ)) (entry.height - 1 / ((index : ℝ) + 1)) →
      labels index = .inherited key)
    (hmain : ∀ index ∈ usedPositions m horizon N time
      (regionPositions m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))) sample, labels index = .main) :
    inheritedEntriesLoad entries N + usedWeight m horizon N time
        (regionPositions m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))) sample ≤
      ∑ index ∈ regionPositions m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))),
        labelCost (run m horizon first sample).physical.registry N index (labels index) := by
  let positions := regionPositions m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))
  let registry := (run m horizon first sample).physical.registry
  have hinherit : inheritedEntriesLoad entries N ≤
      ∑ index ∈ positions, inheritedLabelCost registry N index (labels index) := by
    have hb := trace.inheritedEntriesLoad_le_cost N positions
      (supportedInheritedCost registry N positions labels)
      (supportedInheritedCost_nonneg registry N positions labels)
      (fun index hindex => by simp only [supportedInheritedCost, if_neg hindex]) ?_
    · simpa only [supportedInheritedCost, Finset.sum_ite_mem, Finset.inter_self] using hb
    · intro entry hentry hsome index hindex
      obtain ⟨key, hkey⟩ := Option.isSome_iff_exists.mp hsome
      by_cases hpositive : 0 < Jobs.fractionalLoad N (1 / (index : ℝ))
          (entry.height - 1 / ((index : ℝ) + 1))
      · exact (positive_member_frozen_cost hm horizon first last sample horder N hS hfreeze hvalid hearly
          entry key (hdata entry hentry key hkey) index hindex hpositive labels
          (hinherited entry hentry key hkey index hindex hpositive)).le
      · exact (le_of_not_gt hpositive).trans (supportedInheritedCost_nonneg _ _ _ _ _)
  have hmainCost := usedWeight_le_mainLabelCost m horizon N time positions sample labels hmain
  calc
    _ ≤ (∑ index ∈ positions, inheritedLabelCost registry N index (labels index)) +
        ∑ index ∈ positions, mainLabelCost N index (labels index) := add_le_add hinherit hmainCost
    _ = _ := by simp only [← Finset.sum_add_distrib, ← labelCost_split]; rfl

theorem eventually_source_cost_comparison (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∀ (horizon time first last : ℕ) (sample : AdaptiveQueries.Sample) (N : ℕ),
      time ≤ last → first ≤ last → (1000 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ) →
      (run m horizon first sample).physical.cursor = physicalFreezeIndex m N →
      ∀ entries : List Entry, Trace m (run m horizon time sample).physical entries →
      (∀ entry ∈ entries, RowOccurred m horizon time sample entry) → ∀ labels : ℕ → IndexLabel,
      (∀ entry ∈ entries, ∀ key, entry.parent = some key → ∀ index ∈ entry.members,
        0 < Jobs.fractionalLoad N (1 / (index : ℝ)) (entry.height - 1 / ((index : ℝ) + 1)) →
        labels index = .inherited key) →
      (∀ index ∈ usedPositions m horizon N time
        (regionPositions m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))) sample, labels index = .main) →
      inheritedEntriesLoad entries N + usedWeight m horizon N time
          (regionPositions m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))) sample ≤
        ∑ index ∈ regionPositions m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))),
          labelCost (run m horizon first sample).physical.registry N index (labels index) := by
  obtain ⟨b, hb, hinvariant⟩ := eventually_run_invariant a ha haUpper
  refine ⟨b, hb, ?_⟩
  intro m hm horizon time first last sample N htime hfirst hS hfreeze entries trace hoccurred labels hinherited hmain
  obtain ⟨later⟩ := hinvariant m hm horizon last sample
  apply source_cost_comparison (hb.trans hm) horizon time first last sample hfirst N hS hfreeze
    later.certificate.core.valid_records later.frame.creation_early entries trace ?_ labels hinherited hmain
  intro entry hentry key hkey
  exact rowOccurred_inherited_data_at_future (hb.trans hm) horizon time sample
    (fun index _ => hinvariant m hm horizon index sample) entry key (hoccurred entry hentry) hkey htime

/-- Default main labels outside revealed bins are not real source allocations.
Masking them by the zero-cost label avoids counting future provisional main positions. -/
def cachedLabels (m : ℕ) (runtime : ConstructionRuntime.State) (index : ℕ) : IndexLabel :=
  if index ∈ LabelLedger.cachedPositions m runtime.cached then runtime.physical.labels index else .unrevealed

def cachedSourceCost (registry : Registry) (m N : ℕ) (positions : Finset ℕ)
    (runtime : ConstructionRuntime.State) : ℝ :=
  ∑ index ∈ positions, if index ∈ LabelLedger.cachedPositions m runtime.cached then
    labelCost registry N index (runtime.physical.labels index) else 0

theorem cachedSourceCost_eq_label_sum (registry : Registry) (m N : ℕ) (positions : Finset ℕ)
    (runtime : ConstructionRuntime.State) :
    cachedSourceCost registry m N positions runtime =
      ∑ index ∈ positions, labelCost registry N index (cachedLabels m runtime index) := by
  apply Finset.sum_congr rfl
  intro index _
  by_cases hindex : index ∈ LabelLedger.cachedPositions m runtime.cached
  · simp only [cachedLabels, if_pos hindex]
  · simp only [cachedLabels, if_neg hindex, labelCost]

/-- A fully actual-run inequality, with no label-agreement or future-success
assumption. To compare its right side with the random source experiment, the
separate cached-bin provenance theorem must ensure those bins are good. -/
theorem eventually_actual_cached_source_cost (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∀ (horizon time first last : ℕ) (sample : AdaptiveQueries.Sample) (N : ℕ),
      time ≤ last → first ≤ last → (1000 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ) →
      (run m horizon first sample).physical.cursor = physicalFreezeIndex m N →
      ∀ entries : List Entry, Trace m (run m horizon time sample).physical entries →
      (∀ entry ∈ entries, RowOccurred m horizon time sample entry) →
      inheritedEntriesLoad entries N + usedWeight m horizon N time
          (regionPositions m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))) sample ≤
        cachedSourceCost (run m horizon first sample).physical.registry m N
          (regionPositions m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))) (run m horizon last sample) := by
  obtain ⟨b, hb, hinvariant⟩ := eventually_run_invariant a ha haUpper
  refine ⟨b, hb, ?_⟩
  intro m hm horizon time first last sample N htime hfirst hS hfreeze entries trace hoccurred
  have hm1 := hb.trans hm
  obtain ⟨later⟩ := hinvariant m hm horizon last sample
  have hdata : ∀ entry ∈ entries, ∀ key, entry.parent = some key →
      EntryData m (run m horizon last sample) entry key := by
    intro entry hentry key hkey
    exact rowOccurred_inherited_data_at_future hm1 horizon time sample
      (fun index _ => hinvariant m hm horizon index sample) entry key (hoccurred entry hentry) hkey htime
  rw [cachedSourceCost_eq_label_sum]
  apply source_cost_comparison hm1 horizon time first last sample hfirst N hS hfreeze
    later.certificate.core.valid_records later.frame.creation_early entries trace hdata
    (cachedLabels m (run m horizon last sample))
  · intro entry hentry key hkey index hindex _
    have hd := (hdata entry hentry key hkey).2.2.2.2 index hindex
    have hc := LabelLedger.mem_cachedPositions.mpr hd.2
    simp only [cachedLabels, if_pos hc, hd.1]
  · intro index hindex
    have hd := usedPositions_main_cached_at_future hm1 horizon N time _ sample htime hindex
    have hc := LabelLedger.mem_cachedPositions.mpr hd.2
    simp only [cachedLabels, if_pos hc, hd.1]

end
end TailPacking.RuntimeInherited
