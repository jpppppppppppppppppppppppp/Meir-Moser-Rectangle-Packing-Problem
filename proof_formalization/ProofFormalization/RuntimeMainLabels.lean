import ProofFormalization.RuntimeMainProbability
import ProofFormalization.RuntimeLabelHistory
import ProofFormalization.RuntimeSelectionData

/-! Indices used in actual main-height queries keep their main label for
all later runtime states, protected by the actual immutable cached bins. -/

namespace TailPacking.RuntimeMain

open PackingState Scheduling ConstructionRuntime
open scoped BigOperators

noncomputable section

theorem selected_main_cached_at_future {m : ℕ} (hm : 1 ≤ m) (horizon : ℕ)
    (sample : AdaptiveQueries.Sample) {first last : ℕ} (horder : first ≤ last)
    (hphase : (run m horizon first sample).phase = .height) {index : ℕ}
    (hselected : index ∈ (run m horizon first sample).selected) :
    (run m horizon last sample).physical.labels index = .main ∧
      ∃ bin ∈ (run m horizon last sample).cached, index ∈ LabelLedger.indices m bin := by
  obtain ⟨hmain, bin, hbin, hindex⟩ := (run_height_selectedMain hm sample hphase).2 index hselected
  have hcached := LabelLedger.mem_cachedPositions.mpr ⟨bin, hbin, hindex⟩
  refine ⟨?_, bin, run_cached_mono m horizon sample horder hbin, hindex⟩
  exact (run_labels_eq_on_cached hm horizon sample horder hcached).trans hmain

theorem band_member_main_cached_at_future {m : ℕ} (hm : 1 ≤ m) (horizon N : ℕ)
    (positions : Finset ℕ) (sample : AdaptiveQueries.Sample) {first last : ℕ} (horder : first ≤ last)
    {index : ℕ} (hmember : index ∈ stateBandMembers N positions (run m horizon first sample)) :
    (run m horizon last sample).physical.labels index = .main ∧
      ∃ bin ∈ (run m horizon last sample).cached, index ∈ LabelLedger.indices m bin := by
  have hdata := stateBandMembers_mem hmember
  exact selected_main_cached_at_future hm horizon sample horder hdata.2.1 hdata.2.2.1

/-- No success or geometric invariant is needed: the real selection metadata
and first-revelation immutability suffice for every later time. -/
theorem usedPositions_main_cached_at_future {m : ℕ} (hm : 1 ≤ m) (horizon N time : ℕ)
    (positions : Finset ℕ) (sample : AdaptiveQueries.Sample) {last : ℕ} (horder : time ≤ last)
    {index : ℕ} (hused : index ∈ usedPositions m horizon N time positions sample) :
    (run m horizon last sample).physical.labels index = .main ∧
      ∃ bin ∈ (run m horizon last sample).cached, index ∈ LabelLedger.indices m bin := by
  obtain ⟨first, hfirst, hmember⟩ := Finset.mem_biUnion.mp hused
  have hfirstTime := Finset.mem_range.mp hfirst
  exact band_member_main_cached_at_future hm horizon N positions sample (hfirstTime.le.trans horder) hmember

theorem usedPositions_main_cached {m : ℕ} (hm : 1 ≤ m) (horizon N time : ℕ)
    (positions : Finset ℕ) (sample : AdaptiveQueries.Sample) {index : ℕ}
    (hused : index ∈ usedPositions m horizon N time positions sample) :
    (run m horizon time sample).physical.labels index = .main ∧
      ∃ bin ∈ (run m horizon time sample).cached, index ∈ LabelLedger.indices m bin :=
  usedPositions_main_cached_at_future hm horizon N time positions sample le_rfl hused

theorem usedPositions_subset_future_cached {m : ℕ} (hm : 1 ≤ m) (horizon N time : ℕ)
    (positions : Finset ℕ) (sample : AdaptiveQueries.Sample) {last : ℕ} (horder : time ≤ last) :
    usedPositions m horizon N time positions sample ⊆ LabelLedger.cachedPositions m (run m horizon last sample).cached := by
  intro index hindex
  exact LabelLedger.mem_cachedPositions.mpr
    (usedPositions_main_cached_at_future hm horizon N time positions sample horder hindex).2

/-- The selected positions sit inside the genuinely main-labeled part of any
later finite source region. The source-region filter is explicit. -/
theorem usedPositions_subset_future_main {m : ℕ} (hm : 1 ≤ m) (horizon N time : ℕ)
    (positions : Finset ℕ) (sample : AdaptiveQueries.Sample) {last : ℕ} (horder : time ≤ last) :
    usedPositions m horizon N time positions sample ⊆
      positions.filter (fun index => (run m horizon last sample).physical.labels index = .main) := by
  classical
  intro index hused
  exact Finset.mem_filter.mpr ⟨usedPositions_subset m horizon N time positions sample hused,
    (usedPositions_main_cached_at_future hm horizon N time positions sample horder hused).1⟩

theorem usedWeight_le_future_main_weight {m : ℕ} (hm : 1 ≤ m) (horizon N time : ℕ)
    (positions : Finset ℕ) (sample : AdaptiveQueries.Sample) {last : ℕ} (horder : time ≤ last) :
    usedWeight m horizon N time positions sample ≤
      ∑ index ∈ positions.filter (fun index => (run m horizon last sample).physical.labels index = .main),
        FixedPoolPrincipal.positionWeight N (1 / 1000) index := by
  exact usedWeight_le_terminal m horizon N time positions _ sample
    (usedPositions_subset_future_main hm horizon N time positions sample horder)

theorem usedPositions_ge_origin {m : ℕ} (hm : 1 ≤ m) (horizon N time : ℕ)
    (positions : Finset ℕ) (sample : AdaptiveQueries.Sample) {index : ℕ}
    (hused : index ∈ usedPositions m horizon N time positions sample) : m ≤ index := by
  obtain ⟨_, bin, _, hbin⟩ := usedPositions_main_cached hm horizon N time positions sample hused
  have hstart := (Finset.mem_Ico.mp hbin).1
  have hlower := Bins.binStart_lower m hm bin
  omega

end

end TailPacking.RuntimeMain
