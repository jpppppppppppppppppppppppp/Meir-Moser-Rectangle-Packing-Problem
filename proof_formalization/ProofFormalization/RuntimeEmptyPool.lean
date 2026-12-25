import ProofFormalization.RuntimeLabels

/-! Before any job has been registered, real bin revelation preserves every label. -/

namespace TailPacking.BinRevelation

open Set PackingState Scheduling
noncomputable section

theorem pool_empty_labels_main (registry : Registry) (origin bin : ℕ) (marks : PieceId → ℝ)
    (hpool : pool registry origin bin = ∅) (hgood : Good registry origin bin marks)
    (permutation : Equiv.Perm (Fin (Bins.binLength (Bins.binStart origin bin))))
    (position : Fin (Bins.binLength (Bins.binStart origin bin))) :
    labels registry origin bin marks hgood permutation position = .main := by
  cases hlabel : labels registry origin bin marks hgood permutation position with
  | unrevealed => exact False.elim (labels_ne_unrevealed registry origin bin marks hgood permutation position hlabel)
  | main => rfl
  | inherited key =>
    have hmem := labels_inherited_pool registry origin bin marks hgood permutation position key hlabel
    simp only [hpool, Finset.notMem_empty] at hmem

theorem evaluate_empty_pool (registry : Registry) (origin bin : ℕ) (marks : PieceId → ℝ)
    (hpool : pool registry origin bin = ∅) (mark : ℝ) :
    evaluate registry origin bin marks mark = some (fun _ => .main) := by
  rw [evaluate, dif_pos (pool_empty_good registry origin bin marks hpool)]
  congr 1
  funext position
  exact pool_empty_labels_main registry origin bin marks hpool _ _ position

end
end TailPacking.BinRevelation

namespace TailPacking.ConstructionRuntime

open Set PackingState Scheduling
noncomputable section

theorem empty_registry_labels_main {origin : ℕ} {state : State}
    (hempty : state.physical.registry.registered = ∅)
    (hsources : state.physical.registry.LabelSources state.physical.labels origin)
    (hregular : ∀ index, state.physical.labels index ≠ .unrevealed) :
    ∀ index, state.physical.labels index = .main := by
  intro index
  cases hlabel : state.physical.labels index with
  | unrevealed => exact False.elim (hregular index hlabel)
  | main => rfl
  | inherited key =>
    have hkey := (hsources index key hlabel).1
    simp only [hempty, Finset.notMem_empty] at hkey

theorem finishPermutation_empty_pool_labels_eq {origin : ℕ} {state : State}
    (hpool : BinRevelation.pool state.poolRegistry origin state.currentBin = ∅)
    (hmain : ∀ index, state.physical.labels index = .main) (mark : ℝ) :
    (finishPermutation origin state mark).physical.labels = state.physical.labels := by
  rw [finishPermutation, BinRevelation.evaluate_empty_pool _ _ _ _ hpool]
  funext index
  change LabelLedger.reveal state.physical.labels origin state.currentBin (fun _ => .main) index = _
  unfold LabelLedger.reveal
  split
  · exact (hmain index).symm
  · rfl

theorem finishPermutation_empty_registry_labels_eq {origin : ℕ} {state : State}
    (hempty : state.physical.registry.registered = ∅) (hwork : BinWork origin state)
    (hphase : state.phase = .permutation)
    (hsources : state.physical.registry.LabelSources state.physical.labels origin)
    (hregular : ∀ index, state.physical.labels index ≠ .unrevealed) (mark : ℝ) :
    (finishPermutation origin state mark).physical.labels = state.physical.labels := by
  apply finishPermutation_empty_pool_labels_eq
  · rw [(hwork (Or.inr hphase)).2.1, BinRevelation.pool, hempty, Finset.filter_empty]
  · exact empty_registry_labels_main hempty hsources hregular

theorem run_finishPermutation_empty_registry_labels_eq {origin : ℕ} (horigin : 1 ≤ origin)
    (horizon time : ℕ) (sample : AdaptiveQueries.Sample)
    (hempty : (run origin horizon time sample).physical.registry.registered = ∅)
    (hphase : (run origin horizon time sample).phase = .permutation) (mark : ℝ) :
    (finishPermutation origin (run origin horizon time sample) mark).physical.labels =
      (run origin horizon time sample).physical.labels :=
  finishPermutation_empty_registry_labels_eq hempty (run_binWork horigin horizon time sample) hphase
    (run_records horigin horizon time sample).sources (run_regularLabels horigin horizon time sample).2 mark

end
end TailPacking.ConstructionRuntime
