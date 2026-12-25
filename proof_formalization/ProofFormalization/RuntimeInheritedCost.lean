import ProofFormalization.RuntimeRowDisjoint

/-! Summing actual inherited rows against a finite source allocation cost. -/
namespace TailPacking.PrincipalLedger

open Set PackingState Scheduling
open scoped BigOperators

noncomputable section
set_option maxHeartbeats 800000

/-- Positions outside the source region carry zero comparison cost, so rows
may have arbitrary zero-contribution members outside that region. -/
theorem sum_entry_cost_le_of_support (entries : List Entry) (positions : Finset ℕ)
    (hdisjoint : entries.Pairwise (fun left right => Disjoint left.members right.members))
    (cost : ℕ → ℝ) (hcost : ∀ index, 0 ≤ cost index)
    (hsupport : ∀ index, index ∉ positions → cost index = 0)
    (load : Entry → ℝ) (hload : ∀ entry ∈ entries, load entry ≤ ∑ index ∈ entry.members, cost index) :
    (entries.map load).sum ≤ ∑ index ∈ positions, cost index := by
  have hsub : ∀ entry ∈ entries, entry.members ⊆ entryPositions entries ∪ positions := by
    intro entry he index hi
    exact Finset.mem_union_left _ ((mem_entryPositions entries index).mpr ⟨entry, he, hi⟩)
  have hle := sum_entry_cost_le entries (entryPositions entries ∪ positions) hdisjoint cost hcost hsub load hload
  have heq : (∑ index ∈ positions, cost index) = ∑ index ∈ entryPositions entries ∪ positions, cost index := by
    apply Finset.sum_subset Finset.subset_union_right
    intro index _ hn
    exact hsupport index hn
  rwa [← heq] at hle

/-- Pairwise disjoint materialized tiles turn pointwise inherited allocation
bounds into a bound for the entire persistent principal ledger. -/
theorem Trace.inheritedEntriesLoad_le_cost {m : ℕ} {state : Physical.State} {entries : List Entry}
    (trace : Trace m state entries) (N : ℕ) (positions : Finset ℕ) (cost : ℕ → ℝ)
    (hcost : ∀ index, 0 ≤ cost index)
    (hsupport : ∀ index, index ∉ positions → cost index = 0)
    (hload : ∀ entry ∈ entries, entry.parent.isSome → ∀ index ∈ entry.members,
      Jobs.fractionalLoad N (1 / (index : ℝ)) (entry.height - 1 / ((index : ℝ) + 1)) ≤ cost index) :
    inheritedEntriesLoad entries N ≤ ∑ index ∈ positions, cost index := by
  apply sum_entry_cost_le_of_support (entries.filter (fun entry => entry.parent.isSome)) positions
    (trace.entries_pairwise_disjoint.filter _) cost hcost hsupport (fun entry => entry.load N)
  intro entry he
  have hmem := List.mem_filter.mp he
  exact Finset.sum_le_sum (hload entry hmem.1 hmem.2)

end
end TailPacking.PrincipalLedger
