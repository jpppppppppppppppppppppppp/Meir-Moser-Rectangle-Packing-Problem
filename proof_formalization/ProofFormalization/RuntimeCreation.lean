import ProofFormalization.RuntimeRowSelection
import ProofFormalization.RegistryPersistence

/-! Creation times of actual persistent jobs precede every admissible index. -/

namespace TailPacking.Scheduling.Registry

open PackingState

noncomputable section

def CreationEarly (registry : Registry) : Prop :=
  ∀ key ∈ registry.registered, ∀ i ∈ Windows.admissible (registry.records key).height,
    ((registry.records key).created : ℝ) ≤ (3 / 4 : ℝ) * (i : ℝ)

theorem creationEarly_empty (m : ℕ) : (Registry.empty m).CreationEarly := by
  intro key hkey
  simp [Registry.empty] at hkey

theorem CreationEarly.of_persists {before after : Registry} (hearly : before.CreationEarly)
    (hpersist : Persists before after) (hnoNew : after.registered ⊆ before.registered) : after.CreationEarly := by
  intro key hkey i hi
  have hold := hnoNew hkey
  have hd := hpersist.2 key hold
  rw [hd.2.1] at hi
  rw [hd.2.2]
  exact hearly key hold i hi

theorem CreationEarly.assign {registry : Registry} (hearly : registry.CreationEarly)
    (key : PieceId) (assigned : Finset ℕ) : (registry.assign key assigned).CreationEarly :=
  hearly.of_persists (assign_persists registry key assigned) (Finset.Subset.refl _)

theorem CreationEarly.activate {registry : Registry} (hearly : registry.CreationEarly)
    (key : PieceId) : (registry.activate key).CreationEarly :=
  hearly.of_persists (activate_persists registry key) (Finset.Subset.refl _)

theorem CreationEarly.registerGeometry {registry : Registry} (hearly : registry.CreationEarly)
    (after : State) (created : ℕ)
    (hnew : ∀ key ∈ registry.newGeometryKeys after,
      (created : ℝ) * (after.rectangles key).shortSide ≤ (3 / 4 : ℝ)) :
    (registry.registerGeometry after created).CreationEarly := by
  intro key hkey i hi
  by_cases hold : key ∈ registry.registered
  · rw [registerGeometry_old_record registry after created key hold] at hi ⊢
    exact hearly key hold i hi
  · have hkeyNew : key ∈ registry.newGeometryKeys after := by
      exact (Finset.mem_union.mp hkey).resolve_left hold
    have hrecord := extend_new_record registry (registry.newGeometryKeys after)
      (fun key => JobRecord.fresh (after.rectangles key) created) hkeyNew
    change (registry.registerGeometry after created).records key = _ at hrecord
    rw [hrecord] at hi ⊢
    exact NewJobScale.creation_bound_implies_early (hnew key hkeyNew) hi

end

end TailPacking.Scheduling.Registry

namespace TailPacking.RuntimeGeometry

open PackingState Scheduling EndpointForest PhysicalBudgets

noncomputable section

theorem initial_creationEarly (m : ℕ) : (ConstructionRuntime.initial m).physical.registry.CreationEarly :=
  Registry.creationEarly_empty m

/-- Actual inherited commits establish early creation for their fresh
principal and endpoint records; old started records are retained unchanged. -/
theorem commitInherited_creationEarly {m : ℕ} {state : Physical.State} (core : state.Core m)
    (hm : 1 ≤ m) (hN : AutomaticJobCreation.threshold ≤ state.cursor)
    (hearly : state.registry.CreationEarly)
    (parent : PieceId) (hjob : parent.IsJob) (hactive : parent ∈ state.geometry.active)
    (row : RowPacking.ProcessedRow)
    (hassigned : (state.registry.records parent).assignment = some (rowMembers (.ofProcessed row)))
    (hwidth : row.W = (state.geometry.rectangles parent).longSide)
    (hheight : row.H = (state.geometry.rectangles parent).shortSide)
    (theta : ℝ) (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ)) :
    (state.commitInherited parent (.ofProcessed row) theta (by linarith) (by linarith)).registry.CreationEarly := by
  have ready := AutomaticJobCreation.threshold_conditions hN
  have hcursor : 1 ≤ state.cursor := by have := ready.large; omega
  have hparent := ready.parent_window row.H
    (AutomaticJobCreation.inherited_height_window_bound core hcursor parent hjob hactive row.H hheight)
  have hprops := AutomaticJobCreation.assigned_row_properties core parent hjob hactive (.ofProcessed row) hassigned hheight
  have hafterCore := (AutomaticJobCreation.commitInherited_automatic core hm hN parent hjob hactive row hassigned
    hwidth hheight theta htLower htUpper).1
  apply (hearly.activate parent).registerGeometry
  intro key hkey
  have hnew := AutomaticJobCreation.inherited_newKeys_subset core parent (.ofProcessed row) theta
    (by linarith) (by linarith) hkey
  exact ready.inherited_creation state.geometry state.registry.registered parent (.ofProcessed row)
    _ _ _ theta htLower htUpper hprops.1 hparent.1 row.endpoint_small hafterCore.job_geometry key hnew

/-- The same creation estimate is proved for the actual greedy main batch,
including every principal gap and both terminal children. -/
theorem commitMain_creationEarly {m : ℕ} {a U : ℝ} {state : Physical.State} (core : state.Core m)
    (hm : 1 ≤ m) (hN : AutomaticJobCreation.threshold ≤ state.cursor)
    (hearly : state.registry.CreationEarly)
    (hprimary : PieceId.primary ∈ state.geometry.active)
    (batch : MainRows.MainRowBatch {i | state.labels i = .main} m state.cursor a
      (state.geometry.rectangles .primary).shortSide)
    (hUlower : 1 + MainRows.heightMargin (state.cursor : ℝ) ≤ U)
    (hUupper : U ≤ 11 / 10 - MainRows.heightMargin (state.cursor : ℝ))
    (hfit : MainRows.markedHeight (state.cursor : ℝ) U ≤ (state.geometry.rectangles .primary).longSide)
    (hbefore : ∀ i ∈ state.mainReserved, i < state.cursor)
    (theta : ℝ) (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ)) :
    (state.commitMain (batch.toPrescribedRow hUlower hUupper) hfit theta (by linarith) (by linarith)
      (batch.indices batch.selection.count)).registry.CreationEarly := by
  let row := batch.toPrescribedRow hUlower hUupper
  have ready := AutomaticJobCreation.threshold_conditions hN
  have hcursor : 1 ≤ state.cursor := by have := ready.large; omega
  have hmargin : 0 ≤ MainRows.heightMargin (state.cursor : ℝ) := by unfold MainRows.heightMargin; positivity
  have hU : U ≤ 11 / 10 := by linarith
  have hparent := ready.parent_window row.H (AutomaticJobCreation.marked_height_window_bound hcursor le_rfl hU)
  have hafterCore := (AutomaticJobCreation.commitMain_batch_automatic core hm hN hprimary batch hUlower hUupper
    le_rfl hfit hbefore theta htLower htUpper).1
  have hfuture : ∀ j < row.demand, state.cursor ≤ row.indices j := by
    intro j hj
    exact (batch.member_bounds (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)).1
  have hendpoint : row.endpoint ≤ (1 + Geometry.eta) * row.H := by
    have he : row.endpoint < row.H := (batch.marked_endpoint_bounds hUlower hUupper).2
    have hH := row.height_pos
    norm_num [Geometry.eta]
    linarith
  apply hearly.registerGeometry
  intro key hkey
  have hnew := AutomaticJobCreation.main_newKeys_subset core row hfit theta (by linarith) (by linarith) hkey
  exact ready.main_creation state.geometry state.registry.registered row _ hfit _ _ _ theta htLower htUpper
    hfuture hparent.1 hendpoint hafterCore.job_geometry key hnew

/-- Every actual ready-row runtime split preserves the early-creation
property for all persistent records, including already started jobs. -/
theorem Certificate.finish_creationEarly {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (hm : 1 ≤ m)
    (hN : AutomaticJobCreation.threshold ≤ runtime.physical.cursor)
    (hearly : runtime.physical.registry.CreationEarly)
    (row : RowOperation.PrescribedRow) (hrow : runtime.row = some row)
    (ready : RowReady m a runtime row) (mark : ℝ) :
    (ConstructionRuntime.finishSplit runtime mark).physical.registry.CreationEarly := by
  have ht := ConstructionRuntime.splitMark_bounds mark
  cases ready with
  | inherited key hparent hjob hactive indices hassigned hchecked =>
      let processed := AutomaticJobCreation.materializeAssignment certificate.core hN key hjob hactive indices hassigned
      have heq := checked_assignment_eq certificate.core hN key hjob hactive indices hassigned row hchecked
      have hspec := AutomaticJobCreation.materializeAssignment_spec certificate.core hN key hjob hactive indices hassigned
      have hassignedRow : (runtime.physical.registry.records key).assignment = some (rowMembers (.ofProcessed processed)) :=
        hspec.2.2.symm ▸ hassigned
      rw [finishSplit_inherited runtime (.ofProcessed processed) (hrow.trans (congrArg some heq)) key hparent mark]
      exact commitInherited_creationEarly certificate.core hm hN hearly key hjob hactive processed hassignedRow
        hspec.1 hspec.2.1 _ ht.1 ht.2
  | main hparent hprimary batch U hUlower hUupper hfit hbefore hagrees hnext =>
      have hfitRow := hagrees.height.trans_le hfit
      rw [finishSplit_main runtime row hrow hparent hfitRow mark]
      change (runtime.physical.commitMain row hfitRow (ConstructionRuntime.splitMark mark) _ _
        runtime.selectedNext).registry.CreationEarly
      rw [Physical.State.commitMain_eq_of_prefix runtime.physical hagrees hfitRow hfit _ _ _, hnext]
      exact commitMain_creationEarly certificate.core hm hN hearly hprimary batch hUlower hUupper hfit hbefore _ ht.1 ht.2


theorem nonSplit_step_creationEarly (m horizon : ℕ) (runtime : ConstructionRuntime.State)
    (reply : QueryMachine.Reply) (hearly : runtime.physical.registry.CreationEarly)
    (hnotSplit : runtime.phase ≠ .split) :
    (ConstructionRuntime.step m horizon runtime reply).physical.registry.CreationEarly := by
  apply hearly.of_persists (ConstructionRuntime.step_registry_persists m horizon runtime reply)
  cases hphase : runtime.phase
  case split => exact False.elim (hnotSplit hphase)
  all_goals simp only [ConstructionRuntime.step, hphase]
  all_goals try simp only [ConstructionRuntime.finishQuotas, ConstructionRuntime.cacheBad,
    ConstructionRuntime.finishPermutation, ConstructionRuntime.checkLoads, ConstructionRuntime.checkAllocation,
    ConstructionRuntime.chooseMain, ConstructionRuntime.chooseInherited, ConstructionRuntime.selectRow,
    ConstructionRuntime.finishHeight, ConstructionRuntime.prepareSplit, ConstructionRuntime.prepareQuota,
    ConstructionRuntime.fail]
  all_goals repeat' ((try dsimp only); split)
  all_goals exact Finset.Subset.refl _

/-- Outside a split no job is newly registered; at a split the preceding
actual row-readiness evidence proves the new records early automatically. -/
theorem Certificate.step_creationEarly {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (hm : 1 ≤ m)
    (hN : AutomaticJobCreation.threshold ≤ runtime.physical.cursor)
    (hearly : runtime.physical.registry.CreationEarly)
    (hready : runtime.phase = .split → ∃ row, runtime.row = some row ∧ RowReady m a runtime row)
    (horizon : ℕ) (reply : QueryMachine.Reply) :
    (ConstructionRuntime.step m horizon runtime reply).physical.registry.CreationEarly := by
  by_cases hsplit : runtime.phase = .split
  · obtain ⟨row, hrow, ready⟩ := hready hsplit
    simp only [ConstructionRuntime.step, hsplit]
    exact certificate.finish_creationEarly hm hN hearly row hrow ready _
  · exact nonSplit_step_creationEarly m horizon runtime reply hearly hsplit

end

end TailPacking.RuntimeGeometry
