import ProofFormalization.RuntimeBinFreeze

/-! Deterministic persistence of the literal input checks and bin occupancy. -/

namespace TailPacking.Scheduling.Registry

open PackingState
noncomputable section

theorem Persists.principalLoad_le {before after : Registry} (h : Persists before after) (N : ℕ) :
    before.principalLoad N ≤ after.principalLoad N := by
  classical
  unfold principalLoad
  calc
    _ = ∑ key ∈ before.registered, match key with
        | .principal _ => Jobs.fractionalLoad N (after.records key).width (after.records key).height
        | _ => 0 := by
      apply Finset.sum_congr rfl
      intro key hkey
      cases key <;> simp only
      all_goals exact (h.fractionalLoad_eq N _ hkey).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg h.1
      intro key _ _
      cases key <;> simp only
      all_goals first | exact le_rfl | exact Jobs.fractionalLoad_nonneg _ _ _

theorem Persists.endpointLoad_le {before after : Registry} (h : Persists before after) (N : ℕ) :
    before.endpointLoad N ≤ after.endpointLoad N := by
  classical
  unfold endpointLoad
  calc
    _ = ∑ key ∈ before.registered, match key with
        | .endpoint _ => Jobs.fractionalLoad N (after.records key).width (after.records key).height
        | _ => 0 := by
      apply Finset.sum_congr rfl
      intro key hkey
      cases key <;> simp only
      all_goals exact (h.fractionalLoad_eq N _ hkey).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg h.1
      intro key _ _
      cases key <;> simp only
      all_goals first | exact le_rfl | exact Jobs.fractionalLoad_nonneg _ _ _


end
end TailPacking.Scheduling.Registry

namespace TailPacking.ConstructionRuntime

open Set PackingState Scheduling
noncomputable section

theorem inputFailure_none_of_loads {registry : Registry} {m bin : ℕ}
    (h : ∀ i ∈ LabelLedger.indices m bin,
      registry.principalLoad i ≤ (85 / 100 : ℝ) ∧ registry.endpointLoad i ≤ (1 / 100 : ℝ)) :
    inputFailure registry m bin = none := by
  classical
  have hempty : (LabelLedger.indices m bin).filter (fun i =>
      ¬ (registry.principalLoad i ≤ (85 / 100 : ℝ) ∧ registry.endpointLoad i ≤ (1 / 100 : ℝ))) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact (Finset.mem_filter.mp hi).2 (h i (Finset.mem_filter.mp hi).1)
  simp only [inputFailure, hempty, Finset.not_nonempty_empty, ↓reduceDIte]

theorem inputFailure_none_of_persists {before after : Registry} (h : Registry.Persists before after)
    (m bin : ℕ) (hafter : inputFailure after m bin = none) : inputFailure before m bin = none := by
  apply inputFailure_none_of_loads
  intro i hi
  have hb := inputFailure_none_loads hafter hi
  exact ⟨(h.principalLoad_le i).trans hb.1, (h.endpointLoad_le i).trans hb.2⟩

theorem occupancy_eq_of_frozen_pool {before after : Registry} (h : Registry.Persists before after)
    (m bin : ℕ) (hpool : BinRevelation.pool after m bin = BinRevelation.pool before m bin)
    (marks : PieceId → ℝ) : BinRevelation.occupancy after m bin marks =
      BinRevelation.occupancy before m bin marks := by
  unfold BinRevelation.occupancy
  rw [hpool]
  apply Finset.sum_congr rfl
  intro key hkey
  exact h.quota_eq m bin key (Finset.mem_filter.mp hkey).1 (marks key)

end
end TailPacking.ConstructionRuntime
