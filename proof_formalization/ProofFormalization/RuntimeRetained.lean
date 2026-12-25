import ProofFormalization.RuntimeFrontierCache

/-! Every real registered task retains at least one complete admissible bin. -/

namespace TailPacking.Scheduling.Registry

open PackingState

noncomputable section

def RetainedNonempty (m : ℕ) (registry : Registry) : Prop :=
  ∀ key ∈ registry.registered, (Bins.retainedWindow m (registry.records key).height).Nonempty

theorem retainedNonempty_empty (m : ℕ) : (empty m).RetainedNonempty m := by
  intro key hkey
  simp [empty] at hkey

theorem RetainedNonempty.of_persists {m : ℕ} {before after : Registry}
    (h : before.RetainedNonempty m) (hpersist : Persists before after)
    (hnoNew : after.registered ⊆ before.registered) : after.RetainedNonempty m := by
  intro key hkey
  have hold := hnoNew hkey
  rw [(hpersist.2 key hold).2.1]
  exact h key hold

theorem RetainedNonempty.activate {m : ℕ} {registry : Registry}
    (h : registry.RetainedNonempty m) (key : PieceId) : (registry.activate key).RetainedNonempty m :=
  h.of_persists (activate_persists registry key) (Finset.Subset.refl _)

theorem RetainedNonempty.registerGeometry {m : ℕ} {registry : Registry}
    (h : registry.RetainedNonempty m) (after : State) (created : ℕ)
    (hnew : ∀ key ∈ registry.newGeometryKeys after, (Bins.retainedWindow m (after.rectangles key).shortSide).Nonempty) :
    (registry.registerGeometry after created).RetainedNonempty m := by
  intro key hkey
  by_cases hold : key ∈ registry.registered
  · rw [registerGeometry_old_record registry after created key hold]
    exact h key hold
  · have hk : key ∈ registry.newGeometryKeys after := (Finset.mem_union.mp hkey).resolve_left hold
    have heq := extend_new_record registry (registry.newGeometryKeys after)
      (fun key => JobRecord.fresh (after.rectangles key) created) hk
    change (registry.registerGeometry after created).records key = _ at heq
    rw [heq]
    exact hnew key hk

end

end TailPacking.Scheduling.Registry

namespace TailPacking.RuntimeGeometry

open PackingState Scheduling ConstructionRuntime

noncomputable section

theorem Certificate.finish_retainedNonempty {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (hm : 1 ≤ m)
    (hN : AutomaticJobCreation.threshold ≤ runtime.physical.cursor)
    (hretained : runtime.physical.registry.RetainedNonempty m)
    (row : RowOperation.PrescribedRow) (hrow : runtime.row = some row)
    (ready : RowReady m a runtime row) (mark : ℝ) :
    (finishSplit runtime mark).physical.registry.RetainedNonempty m := by
  have ht := splitMark_bounds mark
  cases ready with
  | inherited key hparent hjob hactive indices hassigned hchecked =>
      let processed := AutomaticJobCreation.materializeAssignment certificate.core hN key hjob hactive indices hassigned
      have heq := checked_assignment_eq certificate.core hN key hjob hactive indices hassigned row hchecked
      have hnew := (AutomaticJobCreation.commitAllocated_automatic certificate.core hm hN key hjob hactive indices hassigned
        (splitMark mark) ht.1 ht.2).2
      rw [finishSplit_inherited runtime (.ofProcessed processed) (hrow.trans (congrArg some heq)) key hparent mark]
      exact (hretained.activate key).registerGeometry _ runtime.physical.cursor (fun key hk => (hnew key hk).2.1)
  | main hparent hprimary batch U hUlower hUupper hfit hbefore hagrees hnext =>
      have hfitRow := hagrees.height.trans_le hfit
      have hnew := (AutomaticJobCreation.commitMain_batch_automatic certificate.core hm hN hprimary batch hUlower hUupper
        le_rfl hfit hbefore (splitMark mark) ht.1 ht.2).2
      rw [finishSplit_main runtime row hrow hparent hfitRow mark]
      change (runtime.physical.commitMain row hfitRow (splitMark mark) _ _ runtime.selectedNext).registry.RetainedNonempty m
      rw [Physical.State.commitMain_eq_of_prefix runtime.physical hagrees hfitRow hfit _ _ _, hnext]
      exact hretained.registerGeometry _ runtime.physical.cursor (fun key hk => (hnew key hk).2.1)

theorem nonSplit_retainedNonempty {m : ℕ} {runtime : ConstructionRuntime.State}
    (hretained : runtime.physical.registry.RetainedNonempty m)
    (hnot : runtime.phase ≠ .split) (horizon : ℕ) (reply : QueryMachine.Reply) :
    (step m horizon runtime reply).physical.registry.RetainedNonempty m := by
  apply hretained.of_persists (step_registry_persists m horizon runtime reply)
  rw [(nonSplit_registered_next m horizon runtime reply hnot).1]

end

end TailPacking.RuntimeGeometry
