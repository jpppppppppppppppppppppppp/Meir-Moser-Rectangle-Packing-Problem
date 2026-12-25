import ProofFormalization.RuntimeMainAccounting
import ProofFormalization.RuntimeMainLabels
import ProofFormalization.SourceRegion

/-! The initial cutoff is respected by source coverage. Padding only positions
below the cutoff recovers the older unrestricted interface without changing
any actual queried main group or its load. -/
namespace TailPacking.RuntimeMain

open Set MeasureTheory PackingState Scheduling ConstructionRuntime ConstructionRuntimeMeasurability
open PrincipalLedger ActualSourcePool
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def CoversPositiveSourcesAfter (m N : ℕ) (positions : Finset ℕ) : Prop :=
  ∀ index : ℕ, m ≤ index →
    (N : ℝ) ^ (4 / 5 : ℝ) - 2 * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) ≤ (index : ℝ) →
    (index : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) → index ∈ positions

def paddedPositions (m N : ℕ) (positions : Finset ℕ) : Finset ℕ :=
  positions ∪ ((Finset.range m).filter (fun index =>
    (N : ℝ) ^ (4 / 5 : ℝ) - 2 * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) ≤ (index : ℝ) ∧
    (index : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ)))

theorem mem_paddedPositions_of_ge {m N index : ℕ} (positions : Finset ℕ) (hindex : m ≤ index) :
    index ∈ paddedPositions m N positions ↔ index ∈ positions := by
  simp [paddedPositions, Nat.not_lt.mpr hindex]

theorem paddedPositions_covers {m N : ℕ} {positions : Finset ℕ}
    (hcover : CoversPositiveSourcesAfter m N positions) :
    CoversPositiveSources N (paddedPositions m N positions) := by
  intro index hlower hupper
  by_cases hindex : m ≤ index
  · exact Finset.mem_union_left _ (hcover index hindex hlower hupper)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_of_not_ge hindex), hlower, hupper⟩)

/-- Every genuine main selection lies at or after the initial index, even on
an execution that later stops at a failed certificate. -/
theorem stateMembers_ge_origin {m : ℕ} (hm : 1 ≤ m) (horizon time : ℕ)
    (sample : AdaptiveQueries.Sample) {index : ℕ}
    (hmember : index ∈ stateMembers (run m horizon time sample)) : m ≤ index := by
  have hphase := stateMembers_nonempty ⟨index, hmember⟩
  have hselected : index ∈ (run m horizon time sample).selected := by
    simpa only [stateMembers, hphase, ↓reduceIte] using hmember
  obtain ⟨_, bin, hbin, hindex⟩ :=
    (run_height_selectedMain hm sample hphase).2 index hselected
  have hlow := (Finset.mem_Ico.mp hindex).1
  have hstart := Bins.binStart_lower m hm bin
  omega

theorem stateBandMembers_padded {m : ℕ} (hm : 1 ≤ m) (horizon N time : ℕ)
    (positions : Finset ℕ) (sample : AdaptiveQueries.Sample) :
    stateBandMembers N (paddedPositions m N positions) (run m horizon time sample) =
      stateBandMembers N positions (run m horizon time sample) := by
  unfold stateBandMembers
  split
  · ext index
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hmember, hposition⟩
      exact ⟨hmember, (mem_paddedPositions_of_ge positions
        (stateMembers_ge_origin hm horizon time sample hmember)).mp hposition⟩
    · rintro ⟨hmember, hposition⟩
      exact ⟨hmember, Finset.mem_union_left _ hposition⟩
  · rfl

theorem usedPositions_padded {m : ℕ} (hm : 1 ≤ m) (horizon N time : ℕ)
    (positions : Finset ℕ) (sample : AdaptiveQueries.Sample) :
    usedPositions m horizon N time (paddedPositions m N positions) sample =
      usedPositions m horizon N time positions sample := by
  simp only [usedPositions, stateBandMembers_padded hm]

theorem queryLoad_padded {m : ℕ} (hm : 1 ≤ m) (horizon N time : ℕ)
    (positions : Finset ℕ) (sample : AdaptiveQueries.Sample) :
    queryLoad m horizon N time (paddedPositions m N positions) sample =
      queryLoad m horizon N time positions sample := by
  apply Finset.sum_congr rfl
  intro index _
  simp only [band_load_eq_actual, stateBandMembers_padded hm]

theorem usedWeight_padded {m : ℕ} (hm : 1 ≤ m) (horizon N time : ℕ)
    (positions : Finset ℕ) (sample : AdaptiveQueries.Sample) :
    usedWeight m horizon N time (paddedPositions m N positions) sample =
      usedWeight m horizon N time positions sample := by
  simp only [usedWeight, usedPositions_padded hm]

/-- Working bins cover precisely the necessary positive-source positions;
there is no assumption relating the initial cutoff to the source lower edge. -/
theorem working_coversPositiveSourcesAfter (m : ℕ) (hm : 1 ≤ m) (N : ℕ) :
    CoversPositiveSourcesAfter m N
      (regionPositions m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))) := by
  intro index hindex hlower hupper
  have hp := Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) (4 / 5 : ℝ)) (3 / 4 : ℝ)
  apply central_subset_working m hm _ index hindex <;> linarith

/-- The original actual accounting theorem now accepts the exact relative
coverage condition; padded positions disappear from the final conclusion. -/
theorem eventually_actual_main_ledger_bound_after (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀, ∀ horizon time N : ℕ, ∀ positions : Finset ℕ,
      (40 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ) → CoversPositiveSourcesAfter m N positions →
      ∀ᵐ sample ∂AdaptiveQueries.sampleLaw,
        ∃ entries, Trace m (run m horizon time sample).physical entries ∧
          (∀ entry ∈ entries, RowOccurred m horizon time sample entry) ∧
          mainEntriesLoad entries N ≤ queryLoad m horizon N time positions sample := by
  obtain ⟨m₀, hm₀, hledger⟩ := eventually_actual_main_ledger_bound a ha haUpper
  refine ⟨m₀, hm₀, ?_⟩
  intro m hm horizon time N positions hS hcover
  have h := hledger m hm horizon time N (paddedPositions m N positions) hS (paddedPositions_covers hcover)
  filter_upwards [h] with sample hs
  simpa only [queryLoad_padded (hm₀.trans hm)] using hs

theorem eventually_actual_working_main_ledger_bound (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀, ∀ horizon time N : ℕ,
      (40 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ) →
      ∀ᵐ sample ∂AdaptiveQueries.sampleLaw,
        ∃ entries, Trace m (run m horizon time sample).physical entries ∧
          (∀ entry ∈ entries, RowOccurred m horizon time sample entry) ∧
          mainEntriesLoad entries N ≤ queryLoad m horizon N time
            (regionPositions m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))) sample := by
  obtain ⟨m₀, hm₀, hledger⟩ := eventually_actual_main_ledger_bound_after a ha haUpper
  exact ⟨m₀, hm₀, fun m hm horizon time N hS => hledger m hm horizon time N _ hS
    (working_coversPositiveSourcesAfter m (hm₀.trans hm) N)⟩

end
end TailPacking.RuntimeMain
