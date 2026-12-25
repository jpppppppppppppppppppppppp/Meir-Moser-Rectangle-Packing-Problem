import ProofFormalization.RuntimePrincipalSupport

/-! The actual row ledger counts each materialized source position at most once. -/
namespace TailPacking.PrincipalLedger

open Set PackingState Scheduling
open scoped BigOperators

noncomputable section
set_option maxHeartbeats 800000

theorem Trace.entries_pairwise_disjoint {m : ℕ} {state : Physical.State} {entries : List Entry}
    (trace : Trace m state entries) : entries.Pairwise (fun left right => Disjoint left.members right.members) := by
  induction trace with
  | initial => simp
  | bookkeeping previous after hgeometry hregistered hpersist ih => exact ih
  | @main before entries previous core row hfit hunused hindices heligible theta ht₀ ht₁ nextMain ih =>
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih⟩
      intro entry he
      apply Finset.disjoint_left.mpr
      intro index hnew hold
      obtain ⟨position, hposition⟩ := (mem_rowMembers row index).mp hnew
      have htile := (previous.entries_members entry he index hold).2.2
      exact hunused position position.isLt (hposition ▸ htile)
  | @inherited before entries previous core parent hparent row hunused hindices heligible theta ht₀ ht₁ ih =>
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih⟩
      intro entry he
      apply Finset.disjoint_left.mpr
      intro index hnew hold
      obtain ⟨position, hposition⟩ := (mem_rowMembers row index).mp hnew
      have htile := (previous.entries_members entry he index hold).2.2
      exact hunused position position.isLt (hposition ▸ htile)

def entryPositions (entries : List Entry) : Finset ℕ :=
  entries.foldr (fun entry accumulated => entry.members ∪ accumulated) ∅

theorem mem_entryPositions (entries : List Entry) (index : ℕ) :
    index ∈ entryPositions entries ↔ ∃ entry ∈ entries, index ∈ entry.members := by
  induction entries with
  | nil => simp [entryPositions]
  | cons entry entries ih =>
      simp only [entryPositions, List.foldr_cons, Finset.mem_union]
      change index ∈ entry.members ∨ index ∈ entryPositions entries ↔ _
      rw [ih]
      simp only [List.mem_cons]
      aesop

theorem entryPositions_subset (entries : List Entry) (positions : Finset ℕ)
    (hsub : ∀ entry ∈ entries, entry.members ⊆ positions) : entryPositions entries ⊆ positions := by
  intro index hindex
  obtain ⟨entry, he, hi⟩ := (mem_entryPositions entries index).mp hindex
  exact hsub entry he hi

theorem sum_member_cost_eq (entries : List Entry)
    (hdisjoint : entries.Pairwise (fun left right => Disjoint left.members right.members))
    (cost : ℕ → ℝ) :
    ((entries.map (fun entry => ∑ index ∈ entry.members, cost index)).sum) =
      ∑ index ∈ entryPositions entries, cost index := by
  classical
  induction entries with
  | nil => simp [entryPositions]
  | cons entry entries ih =>
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hdisjoint
      have hd : Disjoint entry.members (entryPositions entries) := by
        apply Finset.disjoint_left.mpr
        intro index hin htailin
        obtain ⟨other, ho, hi⟩ := (mem_entryPositions entries index).mp htailin
        exact Finset.disjoint_left.mp (hhead other ho) hin hi
      simp only [List.map_cons, List.sum_cons, ih htail]
      change _ = ∑ index ∈ entry.members ∪ entryPositions entries, cost index
      rw [Finset.sum_union hd]

theorem sum_entry_cost_le (entries : List Entry) (positions : Finset ℕ)
    (hdisjoint : entries.Pairwise (fun left right => Disjoint left.members right.members))
    (cost : ℕ → ℝ) (hcost : ∀ index, 0 ≤ cost index)
    (hsub : ∀ entry ∈ entries, entry.members ⊆ positions)
    (load : Entry → ℝ) (hload : ∀ entry ∈ entries, load entry ≤ ∑ index ∈ entry.members, cost index) :
    (entries.map load).sum ≤ ∑ index ∈ positions, cost index := by
  have hsum : (entries.map load).sum ≤
      (entries.map (fun entry => ∑ index ∈ entry.members, cost index)).sum := by
    induction entries with
    | nil => simp
    | cons entry entries ih =>
        simp only [List.map_cons, List.sum_cons]
        have hl := hload entry List.mem_cons_self
        have ht := ih (List.pairwise_cons.mp hdisjoint).2
          (fun old ho => hsub old (List.mem_cons_of_mem _ ho))
          (fun old ho => hload old (List.mem_cons_of_mem _ ho))
        linarith
  rw [sum_member_cost_eq entries hdisjoint cost] at hsum
  apply hsum.trans
  exact Finset.sum_le_sum_of_subset_of_nonneg (entryPositions_subset entries positions hsub)
    (fun index _ _ => hcost index)

end
end TailPacking.PrincipalLedger
