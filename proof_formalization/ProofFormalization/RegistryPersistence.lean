import ProofFormalization.RuntimeCache

/-! Registered job dimensions and creation indices never change. Allocation
and activation update different fields; new geometry only receives fresh keys. -/

namespace TailPacking.Scheduling.Registry

open PackingState

noncomputable section

def Persists (before after : Registry) : Prop :=
  before.registered ⊆ after.registered ∧
    ∀ key ∈ before.registered,
      (after.records key).width = (before.records key).width ∧
      (after.records key).height = (before.records key).height ∧
      (after.records key).created = (before.records key).created

theorem Persists.refl (registry : Registry) : Persists registry registry :=
  ⟨Finset.Subset.refl _, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem Persists.trans {first middle last : Registry}
    (h₁ : Persists first middle) (h₂ : Persists middle last) : Persists first last := by
  refine ⟨h₁.1.trans h₂.1, ?_⟩
  intro key hkey
  have ha := h₁.2 key hkey
  have hb := h₂.2 key (h₁.1 hkey)
  exact ⟨hb.1.trans ha.1, hb.2.1.trans ha.2.1, hb.2.2.trans ha.2.2⟩

theorem assign_persists (registry : Registry) (key : PieceId) (assigned : Finset ℕ) :
    Persists registry (registry.assign key assigned) := by
  refine ⟨Finset.Subset.refl _, ?_⟩
  intro other _
  by_cases heq : other = key
  · subst other
    rw [assign_record]
    exact ⟨rfl, rfl, rfl⟩
  · rw [assign_other_record registry key assigned heq]
    exact ⟨rfl, rfl, rfl⟩

theorem activate_persists (registry : Registry) (key : PieceId) :
    Persists registry (registry.activate key) := by
  refine ⟨Finset.Subset.refl _, ?_⟩
  intro other _
  by_cases heq : other = key <;> simp [activate, heq, JobRecord.activate]

theorem registerGeometry_old_record (registry : Registry) (after : State) (created : ℕ)
    (key : PieceId) (hkey : key ∈ registry.registered) :
    (registry.registerGeometry after created).records key = registry.records key := by
  apply extend_old_record
  exact fun hnew => ((mem_newGeometryKeys registry after key).mp hnew).2.2 hkey

theorem registerGeometry_persists (registry : Registry) (after : State) (created : ℕ) :
    Persists registry (registry.registerGeometry after created) := by
  refine ⟨Finset.subset_union_left, ?_⟩
  intro key hkey
  rw [registerGeometry_old_record registry after created key hkey]
  exact ⟨rfl, rfl, rfl⟩

theorem Persists.quota_eq {before after : Registry} (h : Persists before after)
    (m bin : ℕ) (key : PieceId) (hkey : key ∈ before.registered) (mark : ℝ) :
    ActualJobAllocation.jobQuota m (after.records key) mark bin =
      ActualJobAllocation.jobQuota m (before.records key) mark bin := by
  have hs := h.2 key hkey
  have hlength : ActualJobAllocation.retainedBinLength m (after.records key) =
      ActualJobAllocation.retainedBinLength m (before.records key) := by
    funext bin
    simp only [ActualJobAllocation.retainedBinLength, hs.2.1]
  simp only [ActualJobAllocation.jobQuota, hlength, JobRecord.demand, hs.1, hs.2.1]

theorem Persists.fractionalLoad_eq {before after : Registry} (h : Persists before after)
    (N : ℕ) (key : PieceId) (hkey : key ∈ before.registered) :
    Jobs.fractionalLoad N (after.records key).width (after.records key).height =
      Jobs.fractionalLoad N (before.records key).width (before.records key).height := by
  rw [(h.2 key hkey).1, (h.2 key hkey).2.1]

end

end TailPacking.Scheduling.Registry

namespace TailPacking.ConstructionRuntime

open PackingState Scheduling

noncomputable section

theorem finishSplit_registry_persists (state : State) (mark : ℝ) :
    Registry.Persists state.physical.registry (finishSplit state mark).physical.registry := by
  cases hrow : state.row with
  | none => simpa [finishSplit, hrow, fail] using Registry.Persists.refl state.physical.registry
  | some row =>
    cases hparent : state.parent with
    | some key =>
      simp only [finishSplit, hrow, hparent, Physical.State.commitInherited]
      exact (Registry.activate_persists state.physical.registry key).trans
        (Registry.registerGeometry_persists _ _ _)
    | none =>
      by_cases hfit : row.H ≤ (state.physical.geometry.rectangles .primary).longSide
      · simp only [finishSplit, hrow, hparent, dif_pos hfit, Physical.State.commitMain]
        exact Registry.registerGeometry_persists _ _ _
      · simpa [finishSplit, hrow, hparent, hfit, fail] using Registry.Persists.refl state.physical.registry

theorem step_registry_persists (m horizon : ℕ) (state : State) (reply : QueryMachine.Reply) :
    Registry.Persists state.physical.registry (step m horizon state reply).physical.registry := by
  classical
  cases hphase : state.phase <;> simp only [step, hphase]
  case split => exact finishSplit_registry_persists _ _
  all_goals try simp only [finishQuotas, cacheBad, finishPermutation, checkLoads, checkAllocation,
    chooseMain, chooseInherited, selectRow, finishHeight, prepareSplit, prepareQuota, fail]
  all_goals repeat' ((try dsimp only); split)
  all_goals try dsimp only
  all_goals first | exact Registry.Persists.refl _ | exact Registry.assign_persists _ _ _

theorem run_registry_persists (m horizon : ℕ) (sample : AdaptiveQueries.Sample)
    {first last : ℕ} (horder : first ≤ last) :
    Registry.Persists (run m horizon first sample).physical.registry
      (run m horizon last sample).physical.registry := by
  induction last, horder using Nat.le_induction with
  | base => exact Registry.Persists.refl _
  | @succ last horder ih =>
    apply ih.trans
    unfold run
    rw [QueryMachine.machineState_succ]
    exact step_registry_persists _ _ _ _

theorem run_registered_mono (m horizon : ℕ) (sample : AdaptiveQueries.Sample) :
    Monotone (fun time => (run m horizon time sample).physical.registry.registered) := by
  intro first last horder
  exact (run_registry_persists m horizon sample horder).1

end

end TailPacking.ConstructionRuntime
