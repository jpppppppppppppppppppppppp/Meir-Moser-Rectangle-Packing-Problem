import ProofFormalization.MainCommit

/-!
# The next unreserved main position

The next main position is the first excluded element of the actual greedy
batch. This order invariant proves that a later batch cannot reuse an earlier
main row's members, even when those members were reserved ahead of the cursor.
-/

namespace TailPacking.MainRows.MainRowBatch

open Scheduling

noncomputable section

def next {main : Set ℕ} {m S : ℕ} {a W : ℝ} (batch : MainRowBatch main m S a W) : ℕ :=
  batch.indices batch.selection.count

theorem mem_members_iff {main : Set ℕ} {m S : ℕ} {a W : ℝ}
    (batch : MainRowBatch main m S a W) (n : ℕ) :
    n ∈ batch.members ↔ S ≤ n ∧ n < batch.next ∧ n ∈ main := by
  rw [members, Finset.mem_image]
  simpa only [Finset.mem_range] using selected_iff_before_next batch.selection n

theorem next_mem {main : Set ℕ} {m S : ℕ} {a W : ℝ} (batch : MainRowBatch main m S a W) :
    batch.next ∈ main :=
  ((mem_mainCandidates main S _ _).mp batch.selection.next_in_candidates).2.2

theorem start_lt_next {main : Set ℕ} {m S : ℕ} {a W : ℝ}
    (batch : MainRowBatch main m S a W) : S < batch.next := by
  have h := orderedIndices_strictMonoOn (mainCandidates main S (Bins.binStart m (batch.bin + 2)))
    (lt_trans batch.selection.positive batch.selection.before_end) batch.selection.before_end batch.selection.positive
  simpa only [batch.first_index] using h

theorem rowMembers_toPrescribedRow {main : Set ℕ} {m S : ℕ} {a W U : ℝ}
    (batch : MainRowBatch main m S a W)
    (hUlower : 1 + heightMargin (S : ℝ) ≤ U) (hUupper : U ≤ 11 / 10 - heightMargin (S : ℝ)) :
    rowMembers (batch.toPrescribedRow hUlower hUupper) = batch.members := rfl

end

end TailPacking.MainRows.MainRowBatch

namespace TailPacking.Physical.State

open Set PackingState Scheduling

noncomputable section

structure MainFrontier (m : ℕ) (state : Physical.State) : Prop where
  cursor_le_next : state.cursor ≤ state.nextMain
  next_label : state.labels state.nextMain = .main
  reserved_before : ∀ i ∈ state.mainReserved, i < state.nextMain
  earlier_main_reserved : ∀ i : ℕ, m ≤ i → i < state.nextMain → state.labels i = .main → i ∈ state.mainReserved

theorem initial_mainFrontier (m : ℕ) : (initial m).MainFrontier m := by
  refine ⟨le_rfl, rfl, ?_, ?_⟩
  · intro i hi
    simp [initial] at hi
  · intro i hi hlt
    change i < m at hlt
    omega

theorem mainFrontier_no_reserved_at_cursor {m : ℕ} {state : Physical.State}
    (h : state.MainFrontier m) (hcursor : state.cursor = state.nextMain) :
    ∀ i ∈ state.mainReserved, i < state.cursor := by
  intro i hi
  rw [hcursor]
  exact h.reserved_before i hi

theorem mainFrontier_unplaced_next {m : ℕ} {state : Physical.State}
    (hcore : state.Core m) (h : state.MainFrontier m) :
    PieceId.tile state.nextMain ∉ state.geometry.active := by
  apply Registry.future_main_tiles_fresh hcore.labels_respected hcore.materialized_sources
    h.reserved_before le_rfl h.next_label

theorem advance_mainFrontier {m : ℕ} {state : Physical.State}
    (hcore : state.Core m) (h : state.MainFrontier m)
    (htile : PieceId.tile state.cursor ∈ state.geometry.active) : (state.advance).MainFrontier m := by
  have hne : state.cursor ≠ state.nextMain := by
    intro heq
    rw [heq] at htile
    exact mainFrontier_unplaced_next hcore h htile
  refine ⟨?_, h.next_label, h.reserved_before, h.earlier_main_reserved⟩
  change state.cursor + 1 ≤ state.nextMain
  have hle := h.cursor_le_next
  omega

theorem commitInherited_mainFrontier {m : ℕ} {state : Physical.State}
    (h : state.MainFrontier m) (parent : PieceId) (row : RowOperation.PrescribedRow)
    (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) :
    (state.commitInherited parent row theta ht₀ ht₁).MainFrontier m :=
  ⟨h.cursor_le_next, h.next_label, h.reserved_before, h.earlier_main_reserved⟩

theorem commitMain_mainFrontier {m : ℕ} {state : Physical.State}
    (h : state.MainFrontier m) (hcursor : state.cursor = state.nextMain)
    {a W U : ℝ} (batch : MainRows.MainRowBatch {i | state.labels i = .main} m state.cursor a W)
    (hUlower : 1 + MainRows.heightMargin (state.cursor : ℝ) ≤ U)
    (hUupper : U ≤ 11 / 10 - MainRows.heightMargin (state.cursor : ℝ))
    (hfit : (batch.toPrescribedRow hUlower hUupper).H ≤ (state.geometry.rectangles .primary).longSide)
    (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) :
    (state.commitMain (batch.toPrescribedRow hUlower hUupper) hfit theta ht₀ ht₁ batch.next).MainFrontier m := by
  refine ⟨batch.start_lt_next.le, batch.next_mem, ?_, ?_⟩
  · intro i hi
    change i ∈ state.mainReserved ∪ rowMembers (batch.toPrescribedRow hUlower hUupper) at hi
    rw [MainRows.MainRowBatch.rowMembers_toPrescribedRow] at hi
    rcases Finset.mem_union.mp hi with hold | hnew
    · have hlt := h.reserved_before i hold
      rw [← hcursor] at hlt
      exact hlt.trans batch.start_lt_next
    · exact ((batch.mem_members_iff i).mp hnew).2.1
  · intro i hi hnext hmain
    change i ∈ state.mainReserved ∪ rowMembers (batch.toPrescribedRow hUlower hUupper)
    rw [MainRows.MainRowBatch.rowMembers_toPrescribedRow]
    by_cases hbefore : i < state.cursor
    · apply Finset.mem_union_left
      exact h.earlier_main_reserved i hi (by rwa [← hcursor]) hmain
    · apply Finset.mem_union_right
      exact (batch.mem_members_iff i).mpr ⟨by omega, hnext, hmain⟩

end

end TailPacking.Physical.State
