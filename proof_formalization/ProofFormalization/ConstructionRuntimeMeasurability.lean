import ProofFormalization.RuntimeStateMeasurability
import ProofFormalization.BinRevelationMeasurability

/-! Measurability of every branch of the actual construction program. -/

namespace TailPacking.ConstructionRuntimeMeasurability

open Set MeasureTheory PackingState Scheduling ConstructionRuntime
  ProtocolMeasurability PhysicalMeasurability CheckedRows AllocationMeasurability

noncomputable section

set_option maxHeartbeats 1000000

attribute [local irreducible] Bins.binStart Bins.binLength

@[fun_prop] theorem measurable_cacheBad : Measurable
    (fun input : ConstructionRuntime.State × Failure => cacheBad input.1 input.2) := by
  unfold cacheBad
  fun_prop

theorem measurable_inputFailure (origin : ℕ) : Measurable
    (fun input : Registry × ℕ => inputFailure input.1 origin input.2) := by
  classical
  have hbad : Measurable (fun input : Registry × ℕ => (LabelLedger.indices origin input.2).filter
      (fun index => ¬ (input.1.principalLoad index ≤ (85 / 100 : ℝ) ∧ input.1.endpointLoad index ≤ (1 / 100 : ℝ)))) := by
    apply measurable_dynamic_finset_filter
    · exact (Measurable.of_discrete : Measurable (LabelLedger.indices origin)).comp measurable_snd
    · intro index
      exact ((measurableSet_le ((measurable_principalLoad index).comp measurable_fst) measurable_const).inter
        (measurableSet_le ((measurable_endpointLoad index).comp measurable_fst) measurable_const)).compl
  let evaluate : Finset ℕ × ℕ → Option Failure := fun input =>
    if h : input.1.Nonempty then some (.binInput input.2 (input.1.min' h)) else none
  exact (Measurable.of_discrete : Measurable evaluate).comp (hbad.prodMk measurable_snd)

theorem measurable_requiredBinFailure : Measurable
    (fun input : ConstructionRuntime.State × Finset ℕ => requiredBinFailure input.1 input.2) := by
  classical
  have hbad : Measurable (fun input : ConstructionRuntime.State × Finset ℕ => input.2.filter
      (fun bin => bin ∉ input.1.cached ∨ (input.1.bad bin).isSome)) := by
    apply measurable_dynamic_finset_filter
    · exact measurable_snd
    · intro bin
      have hmem : MeasurableSet {input : ConstructionRuntime.State × Finset ℕ | bin ∈ input.1.cached} :=
        (measurable_runtime_cached.comp measurable_fst) ((Set.to_countable {cached : Finset ℕ | bin ∈ cached}).measurableSet)
      have hfailure : Measurable (fun input : ConstructionRuntime.State × Finset ℕ => (input.1.bad bin).isSome) :=
        (Measurable.of_discrete : Measurable (fun failure : Option Failure => failure.isSome)).comp
          ((measurable_pi_apply bin).comp (measurable_runtime_bad.comp measurable_fst))
      exact hmem.compl.union (hfailure (measurableSet_singleton true))
  have heval : Measurable (fun input : Finset ℕ × (ℕ → Option Failure) =>
      if h : input.1.Nonempty then
        some ((input.2 (input.1.min' h)).getD (.unavailableBin (input.1.min' h))) else none) := by
    apply measurable_from_prod_countable_right
    intro bins
    by_cases h : bins.Nonempty
    · simp only [dif_pos h]
      exact (Measurable.of_discrete : Measurable (fun failure : Option Failure =>
        some (failure.getD (.unavailableBin (bins.min' h))))).comp (measurable_pi_apply (bins.min' h))
    · simp only [dif_neg h]
      exact measurable_const
  exact heval.comp (hbad.prodMk (measurable_runtime_bad.comp measurable_fst))

@[fun_prop] theorem measurable_prepareQuota (origin : ℕ) : Measurable
    (fun input : ConstructionRuntime.State × ℕ => prepareQuota origin input.1 input.2) := by
  have hpool := BinRevelationMeasurability.measurable_pool
    (Input := ConstructionRuntime.State × ℕ) (fun input => input.1.physical.registry)
    (fun _ => origin) Prod.snd
    (measurable_physical_registry.comp (measurable_runtime_physical.comp measurable_fst))
    measurable_const measurable_snd
  have hqueue : Measurable (fun input : ConstructionRuntime.State × ℕ =>
      (BinRevelation.pool input.1.physical.registry origin input.2).toList) :=
    (Measurable.of_discrete : Measurable (Finset.toList : Finset PieceId → List PieceId)).comp hpool
  unfold prepareQuota
  fun_prop

theorem measurable_finishQuotas (origin : ℕ) : Measurable (finishQuotas origin) := by
  classical
  have hfailures := (measurable_inputFailure origin).comp
    (measurable_runtime_poolRegistry.prodMk measurable_runtime_currentBin)
  have hgood := BinRevelationMeasurability.measurableSet_good
    ConstructionRuntime.State.poolRegistry (fun _ => origin) ConstructionRuntime.State.currentBin
    ConstructionRuntime.State.quotaMarks measurable_runtime_poolRegistry measurable_const
    measurable_runtime_currentBin measurable_runtime_quotaMarks
  have hbranches : ∀ result : Option Failure, Measurable (fun state : ConstructionRuntime.State =>
      match result with
      | some reason => cacheBad state reason
      | none => if BinRevelation.Good state.poolRegistry origin state.currentBin state.quotaMarks then
          { state with phase := .permutation } else cacheBad state (.binOccupancy state.currentBin)) := by
    intro result
    cases result with
    | some reason => exact measurable_cacheBad.comp (measurable_id.prodMk measurable_const)
    | none =>
      apply Measurable.ite hgood
      · fun_prop
      · exact measurable_cacheBad.comp (measurable_id.prodMk
          ((Measurable.of_discrete : Measurable Failure.binOccupancy).comp measurable_runtime_currentBin))
  have h := measurable_countable_cases
    (fun state : ConstructionRuntime.State => inputFailure state.poolRegistry origin state.currentBin)
    _ hfailures hbranches
  exact h

theorem measurable_finishPermutation (origin : ℕ) : Measurable
    (fun input : ConstructionRuntime.State × ℝ => finishPermutation origin input.1 input.2) := by
  apply measurable_of_countable_fibers _ (fun input => input.1.currentBin)
    (measurable_runtime_currentBin.comp measurable_fst)
  intro bin
  let Input := {input : ConstructionRuntime.State × ℝ // input.1.currentBin = bin}
  have hstate : Measurable (fun input : Input => input.val.1) := measurable_fst.comp measurable_subtype_coe
  have hmark : Measurable (fun input : Input => unitMark input.val.2) :=
    measurable_unitMark.comp (measurable_snd.comp measurable_subtype_coe)
  have hevaluate := (BinRevelationMeasurability.measurable_evaluate origin bin).comp
    ((measurable_runtime_poolRegistry.comp hstate).prodMk
      ((measurable_runtime_quotaMarks.comp hstate).prodMk hmark))
  have hbin : ∀ input : Input, input.val.1.currentBin = bin := fun input => input.property
  have heq : (fun input : Input => finishPermutation origin input.val.1 input.val.2) =
      (fun input : Input => finishPermutation origin { input.val.1 with currentBin := bin } input.val.2) := by
    funext input
    have hcopy : ({ input.val.1 with currentBin := bin } : ConstructionRuntime.State) = input.val.1 := by
      apply runtimeCoordinates_injective
      simp [runtimeCoordinates, input.property]
    rw [hcopy]
  rw [heq]
  dsimp only [finishPermutation]
  convert (measurable_countable_option_match (Input := Input) (Output := ConstructionRuntime.State) _
    (fun input => cacheBad { input.val.1 with currentBin := bin } (.binOccupancy bin))
    (fun labels input =>
      { input.val.1 with
        physical := input.val.1.physical.commitLabels (LabelLedger.reveal input.val.1.physical.labels origin bin labels)
        phase := .revealNext
        cached := insert bin input.val.1.cached
        bad := Function.update input.val.1.bad bin none
        snapshots := Function.update input.val.1.snapshots bin
          (some ⟨input.val.1.poolRegistry, input.val.1.quotaMarks, unitMark input.val.2⟩)
        currentBin := bin }) hevaluate ?_) using 1
  · funext input
    dsimp only [Function.comp_apply, id_eq]
    cases BinRevelation.evaluate input.val.1.poolRegistry origin bin input.val.1.quotaMarks (unitMark input.val.2) <;> rfl
  · intro optionalLabels
    cases optionalLabels with
    | none =>
        have hcopy : Measurable (fun input : Input => { input.val.1 with currentBin := bin }) := by fun_prop
        exact measurable_cacheBad.comp (hcopy.prodMk measurable_const)
    | some labels =>
        dsimp only
        have hreveal := (measurable_reveal_fixed origin bin).comp
          ((measurable_physical_labels.comp (measurable_runtime_physical.comp hstate)).prodMk
            (measurable_const : Measurable (fun _ : Input => labels)))
        have hphysical := measurable_commitLabels _ _ (measurable_runtime_physical.comp hstate) hreveal
        apply measurable_runtime_mk <;> first | exact hphysical | fun_prop

theorem measurable_checkLoads : Measurable checkLoads := by
  have hprincipal := measurable_principalLoad_joint.comp
    ((measurable_physical_cursor.comp measurable_runtime_physical).prodMk
      (measurable_physical_registry.comp measurable_runtime_physical))
  have hendpoint := measurable_endpointLoad_joint.comp
    ((measurable_physical_cursor.comp measurable_runtime_physical).prodMk
      (measurable_physical_registry.comp measurable_runtime_physical))
  unfold checkLoads
  apply Measurable.ite (measurableSet_lt measurable_const hprincipal)
  · exact measurable_runtime_fail.comp (measurable_id.prodMk
      ((Measurable.of_discrete : Measurable Failure.principalLoad).comp
        (measurable_physical_cursor.comp measurable_runtime_physical)))
  · apply Measurable.ite (measurableSet_lt measurable_const hendpoint)
    · exact measurable_runtime_fail.comp (measurable_id.prodMk
        ((Measurable.of_discrete : Measurable Failure.endpointLoad).comp
          (measurable_physical_cursor.comp measurable_runtime_physical)))
    · have hqueue := (Measurable.of_discrete : Measurable (Finset.toList : Finset PieceId → List PieceId)).comp
        (measurable_registry_registered.comp (measurable_physical_registry.comp measurable_runtime_physical))
      fun_prop

theorem measurable_checkAllocation (origin : ℕ) : Measurable
    (fun input : ConstructionRuntime.State × PieceId => checkAllocation origin input.1 input.2) := by
  classical
  have hstate : Measurable (fun input : ConstructionRuntime.State × PieceId => input.1) := measurable_fst
  have hphysical := measurable_runtime_physical.comp hstate
  have hregistry := measurable_physical_registry.comp hphysical
  have hjob := measurable_dynamic_evaluation Prod.snd _ measurable_snd
    (measurable_registry_records.comp hregistry)
  have hcursor := measurable_physical_cursor.comp hphysical
  have hstarted : Measurable (fun input : ConstructionRuntime.State × PieceId =>
      (input.1.physical.registry.records input.2).assignment.isSome) :=
    (Measurable.of_discrete : Measurable (fun assigned : Option (Finset ℕ) => assigned.isSome)).comp
      (measurable_job_assignment.comp hjob)
  have hfirst := Jobs.measurable_windowFirst.comp (measurable_job_height.comp hjob)
  have hskip := (hstarted (measurableSet_singleton true)).union (measurableSet_lt hcursor hfirst)
  have hbins := (measurable_completeBins origin).comp (measurable_job_height.comp hjob)
  have hfailures := measurable_requiredBinFailure.comp (hstate.prodMk hbins)
  have hassigned := (measurable_assignment origin).comp
    ((measurable_physical_labels.comp hphysical).prodMk (hjob.prodMk measurable_snd))
  have hcard := (Measurable.of_discrete : Measurable (Finset.card : Finset ℕ → ℕ)).comp hassigned
  have hdemand := measurable_job_demand.comp hjob
  unfold checkAllocation
  apply Measurable.ite hskip hstate
  convert (measurable_countable_option_match (Input := ConstructionRuntime.State × PieceId)
    (Output := ConstructionRuntime.State) _
    (fun input =>
      let assigned := ActualJobAllocation.assignment input.1.physical.labels origin
        (input.1.physical.registry.records input.2) input.2
      if assigned.card = (input.1.physical.registry.records input.2).demand then
        { input.1 with physical := input.1.physical.commitAssignment input.2 assigned }
      else fail input.1 (.allocation input.2))
    (fun reason input => fail input.1 reason) hfailures ?_) using 1
  · funext input
    dsimp only [Function.comp_apply, id_eq]
    cases requiredBinFailure input.1 (Bins.completeBins origin (input.1.physical.registry.records input.2).height) <;> rfl
  · intro result
    cases result with
    | some reason => exact measurable_runtime_fail.comp (hstate.prodMk measurable_const)
    | none =>
        apply Measurable.ite (measurableSet_eq_fun hcard hdemand)
        · have hnew := measurable_commitAssignment _ Prod.snd _ hphysical measurable_snd hassigned
          dsimp only
          apply measurable_runtime_mk <;> first | exact hnew | fun_prop
        · exact measurable_runtime_fail.comp (hstate.prodMk
            ((Measurable.of_discrete : Measurable Failure.allocation).comp measurable_snd))

theorem measurable_chooseMain (origin : ℕ) : Measurable (chooseMain origin) := by
  classical
  have hfirst := measurable_physical_cursor.comp measurable_runtime_physical
  have hbin : Measurable (fun state : ConstructionRuntime.State =>
      MainSelectionMeasurability.containingBin origin state.physical.cursor) :=
    (Measurable.of_discrete : Measurable (MainSelectionMeasurability.containingBin origin)).comp hfirst
  have hrequired := (Measurable.of_discrete : Measurable (fun bin : ℕ => ({bin, bin + 1} : Finset ℕ))).comp hbin
  have hfailure := measurable_requiredBinFailure.comp (measurable_id.prodMk hrequired)
  have hrectangle := measurable_physical_rectangle ConstructionRuntime.State.physical (fun _ => .primary)
    measurable_runtime_physical measurable_const
  have hwidth := measurable_rectangle_shortSide.comp hrectangle
  have hmain : ∀ index, MeasurableSet {state : ConstructionRuntime.State | state.physical.labels index = .main} :=
    fun index => measurableSet_eq_fun
      ((measurable_pi_apply index).comp (measurable_physical_labels.comp measurable_runtime_physical)) measurable_const
  have hendpoint := (Measurable.of_discrete : Measurable (fun bin : ℕ => Bins.binStart origin (bin + 2))).comp hbin
  have hcandidates := MainSelectionMeasurability.measurable_mainCandidates
    (fun state : ConstructionRuntime.State => {index | state.physical.labels index = .main})
    (fun state => state.physical.cursor) _ hmain hfirst hendpoint
  have hreserve := (Measurable.of_discrete : Measurable (fun first : ℕ => MainRows.mainReserve (first : ℝ))).comp hfirst
  have hcount := MainSelectionMeasurability.measurable_checkedCount.comp
    (hcandidates.prodMk (hwidth.prodMk hreserve))
  have hnext := (Measurable.of_discrete : Measurable
    (fun input : Finset ℕ × ℕ => MainRows.orderedIndices input.1 input.2)).comp (hcandidates.prodMk hcount)
  have hselected := MainSelectionMeasurability.measurable_mainSelectedMembers
    (fun state : ConstructionRuntime.State => {index | state.physical.labels index = .main})
    (fun _ => origin) (fun state => state.physical.cursor) _ hmain measurable_const hfirst hwidth
  have hmargin := (Measurable.of_discrete : Measurable (fun first : ℕ => MainRows.heightMargin (first : ℝ))).comp hfirst
  unfold chooseMain
  convert (measurable_countable_option_match (Input := ConstructionRuntime.State)
    (Output := ConstructionRuntime.State) _
    (fun state =>
      if MainRows.heightMargin (state.physical.cursor : ℝ) ≤ 1 / 20 then
        let first := state.physical.cursor
        let bin := MainSelectionMeasurability.containingBin origin first
        let width := (state.physical.geometry.rectangles .primary).shortSide
        let candidates := MainRows.mainCandidates {index | state.physical.labels index = .main} first
          (Bins.binStart origin (bin + 2))
        let count := MainSelectionMeasurability.checkedCount candidates width (MainRows.mainReserve first)
        { state with
          phase := .height
          selected := MainSelectionMeasurability.mainSelectedMembers {index | state.physical.labels index = .main} origin first width
          selectedNext := MainRows.orderedIndices candidates count
          parent := none
          row := none }
      else fail state .rowGeometry)
    (fun reason state => fail state reason) hfailure ?_) using 1
  · funext input
    dsimp only [Function.comp_apply, id_eq]
    cases requiredBinFailure input {MainSelectionMeasurability.containingBin origin input.physical.cursor, MainSelectionMeasurability.containingBin origin input.physical.cursor + 1} <;> rfl
  · intro result
    cases result with
    | some reason => exact measurable_runtime_fail.comp (measurable_id.prodMk measurable_const)
    | none =>
        apply Measurable.ite (measurableSet_le hmargin measurable_const)
        · dsimp only
          apply measurable_runtime_mk <;> first | exact hselected | exact hnext | fun_prop
        · exact measurable_runtime_fail.comp (measurable_id.prodMk measurable_const)

theorem measurable_chooseInherited : Measurable
    (fun input : ConstructionRuntime.State × PieceId => chooseInherited input.1 input.2) := by
  have hphysical := measurable_runtime_physical.comp (measurable_fst : Measurable (Prod.fst : ConstructionRuntime.State × PieceId → _))
  have hrecords := measurable_registry_records.comp (measurable_physical_registry.comp hphysical)
  have hjob := measurable_dynamic_evaluation Prod.snd _ measurable_snd hrecords
  have hassignment := measurable_job_assignment.comp hjob
  have hrectangle := measurable_physical_rectangle _ Prod.snd hphysical measurable_snd
  unfold chooseInherited
  convert (measurable_countable_option_match (Input := ConstructionRuntime.State × PieceId)
    (Output := ConstructionRuntime.State) _ (fun input => fail input.1 (.allocation input.2))
    (fun assigned input =>
      let rectangle := input.1.physical.geometry.rectangles input.2
      match checkRow rectangle.longSide rectangle.shortSide assigned with
      | none => fail input.1 .rowGeometry
      | some row => { input.1 with phase := .prepareSplit, row := some row, parent := some input.2 }) hassignment ?_) using 1
  · funext input
    dsimp only [Function.comp_apply, id_eq]
    cases (input.1.physical.registry.records input.2).assignment <;> rfl
  · intro assigned
    cases assigned with
    | none => exact measurable_runtime_fail.comp (measurable_fst.prodMk
        ((Measurable.of_discrete : Measurable Failure.allocation).comp measurable_snd))
    | some members =>
        have hchecked := measurable_checkRow.comp
          ((measurable_rectangle_longSide.comp hrectangle).prodMk
            ((measurable_rectangle_shortSide.comp hrectangle).prodMk
              (measurable_const : Measurable (fun _ : ConstructionRuntime.State × PieceId => members))))
        apply measurable_row_cases _ _ _ hchecked
        · exact measurable_runtime_fail.comp (measurable_fst.prodMk measurable_const)
        · fun_prop

theorem measurable_selectRow (origin : ℕ) : Measurable (selectRow origin) := by
  have hfirst := measurable_physical_cursor.comp measurable_runtime_physical
  have htile := (Measurable.of_discrete : Measurable PieceId.tile).comp hfirst
  have hactive := measurable_state_active.comp (measurable_physical_geometry.comp measurable_runtime_physical)
  have hmem := (htile.prodMk hactive) ((Set.to_countable {pair : PieceId × Finset PieceId | pair.1 ∈ pair.2}).measurableSet)
  have hlabel := measurable_dynamic_evaluation _ _ hfirst
    (measurable_physical_labels.comp measurable_runtime_physical)
  unfold selectRow
  apply Measurable.ite hmem
  · fun_prop
  · apply measurable_countable_cases (Input := ConstructionRuntime.State) (Output := ConstructionRuntime.State)
      _ (fun (label : IndexLabel) (state : ConstructionRuntime.State) =>
      match label with
      | .unrevealed => fail state .unavailableLabel
      | .main => chooseMain origin state
      | .inherited key => chooseInherited state key) hlabel
    intro label
    cases label with
    | unrevealed => exact measurable_runtime_fail.comp (measurable_id.prodMk measurable_const)
    | main => exact measurable_chooseMain origin
    | inherited key => exact measurable_chooseInherited.comp (measurable_id.prodMk measurable_const)

theorem measurable_markedHeight : Measurable
    (fun input : ℕ × ℝ => MainRows.markedHeight (input.1 : ℝ) input.2) := by
  apply measurable_from_prod_countable_right
  intro first
  dsimp only [MainRows.markedHeight]
  exact measurable_const.add (measurable_id.mul measurable_const)

theorem measurable_finishHeight : Measurable
    (fun input : ConstructionRuntime.State × ℝ => finishHeight input.1 input.2) := by
  have hstate : Measurable (Prod.fst : ConstructionRuntime.State × ℝ → ConstructionRuntime.State) := measurable_fst
  have hphysical := measurable_runtime_physical.comp hstate
  have hrectangle := measurable_physical_rectangle _ (fun _ => .primary) hphysical measurable_const
  have hwidth := measurable_rectangle_shortSide.comp hrectangle
  have hfirst := measurable_physical_cursor.comp hphysical
  have hheightMark := measurable_heightMark.comp (hfirst.prodMk measurable_snd)
  have hheight := measurable_markedHeight.comp (hfirst.prodMk hheightMark)
  have hchecked := measurable_checkRow.comp (hwidth.prodMk
    (hheight.prodMk (measurable_runtime_selected.comp hstate)))
  unfold finishHeight
  apply measurable_row_cases _ _ _ hchecked
  · exact measurable_runtime_fail.comp (hstate.prodMk measurable_const)
  · fun_prop

theorem measurable_prepareSplit : Measurable prepareSplit := by
  unfold prepareSplit
  apply measurable_row_cases _ _ _ measurable_runtime_row
  · exact measurable_runtime_fail.comp (measurable_id.prodMk measurable_const)
  · have hheight : Measurable (fun input : RowOperation.PrescribedRow × ConstructionRuntime.State =>
        input.2.cutHeight + input.1.H) := by fun_prop
    have hboundary : Measurable (fun input : RowOperation.PrescribedRow × ConstructionRuntime.State =>
        input.2.endpointBoundary + (2 * input.1.H + input.1.endpoint)) := by fun_prop
    apply Measurable.ite (measurableSet_lt measurable_const hheight)
    · exact measurable_runtime_fail.comp (measurable_snd.prodMk measurable_const)
    · apply Measurable.ite (measurableSet_lt measurable_const hboundary)
      · exact measurable_runtime_fail.comp (measurable_snd.prodMk measurable_const)
      · fun_prop

instance optionalPhysical_measurableSpace : MeasurableSpace (Option Physical.State) :=
  MeasurableSpace.comap (Equiv.optionEquivSumPUnit.{0, 0} Physical.State)
    (inferInstance : MeasurableSpace (Physical.State ⊕ PUnit))

theorem measurable_optionalPhysical_some : Measurable (some : Physical.State → Option Physical.State) :=
  measurable_comap_iff.mpr measurable_inl

theorem measurable_optionalPhysical_match {Input Output : Type*} [MeasurableSpace Input] [MeasurableSpace Output]
    (physical : Input → Option Physical.State) (onNone : Input → Output)
    (onSome : Physical.State → Input → Output)
    (hp : Measurable physical) (hn : Measurable onNone)
    (hs : Measurable (fun pair : Physical.State × Input => onSome pair.1 pair.2)) :
    Measurable (fun input => match physical input with | none => onNone input | some state => onSome state input) := by
  have hencode : Measurable (Equiv.optionEquivSumPUnit.{0, 0} Physical.State) := comap_measurable _
  have h := (hs.sumElim (hn.comp measurable_snd)).comp
    ((MeasurableEquiv.sumProdDistrib Physical.State PUnit Input).measurable.comp
      ((hencode.comp hp).prodMk measurable_id))
  convert h using 1
  funext input
  dsimp only [Function.comp_apply, id_eq]
  cases hphysical : physical input <;> simp only [hphysical] <;> rfl

abbrev SplitInput := RowOperation.PrescribedRow × ConstructionRuntime.State × ℝ

theorem splitMark_nonnegative (mark : ℝ) : 0 ≤ splitMark mark :=
  le_trans (by norm_num) (splitMark_bounds mark).1

theorem splitMark_le_one (mark : ℝ) : splitMark mark ≤ 1 :=
  le_trans (splitMark_bounds mark).2 (by norm_num)

/-- Exactly the optional physical subexpression of `finishSplit`. -/
def splitAfter (input : SplitInput) : Option Physical.State := by
  classical
  exact match input.2.1.parent with
    | some key => some (input.2.1.physical.commitInherited key input.1 (splitMark input.2.2)
        (splitMark_nonnegative _) (splitMark_le_one _))
    | none => if hfit : input.1.H ≤ (input.2.1.physical.geometry.rectangles .primary).longSide then
        some (input.2.1.physical.commitMain input.1 hfit (splitMark input.2.2)
          (splitMark_nonnegative _) (splitMark_le_one _) input.2.1.selectedNext) else none

theorem measurable_splitAfter : Measurable splitAfter := by
  classical
  have hrow : Measurable (Prod.fst : SplitInput → RowOperation.PrescribedRow) := measurable_fst
  have hstate : Measurable (fun input : SplitInput => input.2.1) := measurable_snd.fst
  have hphysical := measurable_runtime_physical.comp hstate
  have htheta : Measurable (fun input : SplitInput => splitMark input.2.2) :=
    measurable_splitMark.comp measurable_snd.snd
  have hrectangle := measurable_physical_rectangle _ (fun _ => .primary) hphysical measurable_const
  have hfit := measurableSet_le (measurable_row_height.comp hrow)
    (measurable_rectangle_longSide.comp hrectangle)
  unfold splitAfter
  convert (measurable_countable_option_match (Input := SplitInput) (Output := Option Physical.State)
    _ (fun input => if hfit : input.1.H ≤ (input.2.1.physical.geometry.rectangles .primary).longSide then
      some (input.2.1.physical.commitMain input.1 hfit (splitMark input.2.2)
        (splitMark_nonnegative _) (splitMark_le_one _) input.2.1.selectedNext) else none)
    (fun key input => some (input.2.1.physical.commitInherited key input.1 (splitMark input.2.2)
      (splitMark_nonnegative _) (splitMark_le_one _))) (measurable_runtime_parent.comp hstate) ?_) using 1
  · funext input
    dsimp only [Function.comp_apply, id_eq]
    cases input.2.1.parent <;> rfl
  · intro parent
    cases parent with
    | some key =>
        exact measurable_optionalPhysical_some.comp (measurable_commitInherited _ _ _ _
          (fun input : SplitInput => splitMark_nonnegative input.2.2)
          (fun input : SplitInput => splitMark_le_one input.2.2)
          hphysical measurable_const hrow htheta)
    | none =>
        dsimp only
        have hsuccess := measurable_optionalPhysical_some.comp (measurable_commitMain
          (fun input : {input : SplitInput // input.1.H ≤ (input.2.1.physical.geometry.rectangles .primary).longSide} => input.val.2.1.physical)
          (fun input => input.val.1) (fun input => input.property)
          (fun input => splitMark input.val.2.2)
          (fun input => splitMark_nonnegative input.val.2.2) (fun input => splitMark_le_one input.val.2.2)
          (fun input => input.val.2.1.selectedNext)
          (hphysical.comp measurable_subtype_coe) (hrow.comp measurable_subtype_coe)
          (htheta.comp measurable_subtype_coe)
          ((measurable_runtime_selectedNext.comp hstate).comp measurable_subtype_coe))
        exact Measurable.dite hsuccess measurable_const hfit

theorem measurable_finishSplit : Measurable
    (fun input : ConstructionRuntime.State × ℝ => finishSplit input.1 input.2) := by
  unfold finishSplit
  apply measurable_row_cases _ _ _ (measurable_runtime_row.comp measurable_fst)
  · exact measurable_runtime_fail.comp (measurable_fst.prodMk measurable_const)
  · change Measurable (fun input : SplitInput => match splitAfter input with
      | none => fail input.2.1 .rowGeometry
      | some physical =>
        { input.2.1 with
          phase := .advance
          physical := physical
          cutHeight := input.2.1.cutHeight + input.1.H
          endpointBoundary := input.2.1.endpointBoundary + (2 * input.1.H + input.1.endpoint) })
    apply measurable_optionalPhysical_match _ _ _ measurable_splitAfter
    · exact measurable_runtime_fail.comp (measurable_snd.fst.prodMk measurable_const)
    · fun_prop

attribute [local irreducible] cacheBad inputFailure requiredBinFailure prepareQuota finishQuotas
  finishPermutation checkLoads checkAllocation chooseMain chooseInherited selectRow finishHeight
  prepareSplit finishSplit

def stepAtPhase (m horizon : ℕ) (phase : Phase) (state : ConstructionRuntime.State)
    (reply : QueryMachine.Reply) : ConstructionRuntime.State := by
  classical
  exact match phase with
  | .prepare => if horizon < state.physical.cursor then { state with phase := .success }
    else { state with phase := .revealNext }
  | .revealNext => match RevealSchedule.nextDue m state.physical.cursor state.cached with
    | none => { state with phase := .checkLoads }
    | some bin => prepareQuota m state bin
  | .quota => match state.quotaQueue with
    | [] => finishQuotas m state
    | key :: rest => { state with
        quotaQueue := rest
        quotaMarks := Function.update state.quotaMarks key (unitMark (reply.getD 0)) }
  | .permutation => finishPermutation m state (reply.getD 0)
  | .checkLoads => checkLoads state
  | .allocations => match state.allocationQueue with
    | [] => { state with phase := .selectRow }
    | key :: rest => checkAllocation m { state with allocationQueue := rest } key
  | .selectRow => selectRow m state
  | .height => finishHeight state (reply.getD 0)
  | .prepareSplit => prepareSplit state
  | .split => finishSplit state (reply.getD 0)
  | .advance => if PieceId.tile state.physical.cursor ∈ state.physical.geometry.active then
      { state with physical := state.physical.advance, phase := .prepare }
    else fail state .unplacedIndex
  | .success => state
  | .failure _ => state

theorem step_eq_stepAtPhase (origin horizon : ℕ) (state : ConstructionRuntime.State)
    (reply : QueryMachine.Reply) :
    step origin horizon state reply = stepAtPhase origin horizon state.phase state reply := rfl

abbrev RuntimeInput := ConstructionRuntime.State × QueryMachine.Reply

theorem measurable_stepAtPhase (origin horizon : ℕ) (phase : Phase) : Measurable
    (fun input : ConstructionRuntime.State × QueryMachine.Reply =>
      stepAtPhase origin horizon phase input.1 input.2) := by
  classical
  have hstate : Measurable (fun input : RuntimeInput => input.1) := measurable_fst
  have hreply : Measurable (fun input : RuntimeInput => input.2.getD 0) :=
    (measurable_reply_getD 0).comp measurable_snd
  have hphysical := measurable_runtime_physical.comp hstate
  have hcursor := measurable_physical_cursor.comp hphysical
  unfold stepAtPhase
  cases phase with
  | prepare =>
      dsimp only
      apply Measurable.ite (measurableSet_lt measurable_const hcursor) <;> fun_prop
  | revealNext =>
      dsimp only
      have hdue := (Measurable.of_discrete : Measurable (fun pair : ℕ × Finset ℕ =>
        RevealSchedule.nextDue origin pair.1 pair.2)).comp
          (hcursor.prodMk (measurable_runtime_cached.comp hstate))
      convert (measurable_countable_option_match (Input := RuntimeInput) (Output := ConstructionRuntime.State) _
        (fun input => { input.1 with phase := .checkLoads })
        (fun bin input => prepareQuota origin input.1 bin) hdue ?_) using 1
      · funext input
        dsimp only [Function.comp_apply]
        cases RevealSchedule.nextDue origin input.1.physical.cursor input.1.cached <;> rfl
      ·
        intro result
        cases result with
        | none => fun_prop
        | some bin => exact (measurable_prepareQuota origin).comp (hstate.prodMk measurable_const)
  | quota =>
      dsimp only
      convert (measurable_countable_list_match (Input := RuntimeInput) (Output := ConstructionRuntime.State) _
        (fun input => finishQuotas origin input.1)
        (fun key rest input =>
          { input.1 with
            quotaQueue := rest
            quotaMarks := Function.update input.1.quotaMarks key (unitMark (input.2.getD 0)) })
        (measurable_runtime_quotaQueue.comp hstate) ?_) using 1
      · funext input
        dsimp only [Function.comp_apply]
        cases input.1.quotaQueue <;> rfl
      · intro queue
        cases queue with
        | nil => exact (measurable_finishQuotas origin).comp hstate
        | cons key rest =>
            dsimp only
            have hmark := measurable_unitMark.comp hreply
            fun_prop
  | permutation =>
      dsimp only
      exact (measurable_finishPermutation origin).comp (hstate.prodMk hreply)
  | checkLoads =>
      dsimp only
      exact measurable_checkLoads.comp hstate
  | allocations =>
      dsimp only
      convert (measurable_countable_list_match (Input := RuntimeInput) (Output := ConstructionRuntime.State) _
        (fun input => { input.1 with phase := .selectRow })
        (fun key rest input => checkAllocation origin { input.1 with allocationQueue := rest } key)
        (measurable_runtime_allocationQueue.comp hstate) ?_) using 1
      · funext input
        dsimp only [Function.comp_apply]
        cases input.1.allocationQueue <;> rfl
      · intro queue
        cases queue with
        | nil => fun_prop
        | cons key rest =>
            have hnew : Measurable (fun input : RuntimeInput => { input.1 with allocationQueue := rest }) := by fun_prop
            exact (measurable_checkAllocation origin).comp (hnew.prodMk measurable_const)
  | selectRow =>
      dsimp only
      exact (measurable_selectRow origin).comp hstate
  | height =>
      dsimp only
      exact measurable_finishHeight.comp (hstate.prodMk hreply)
  | prepareSplit =>
      dsimp only
      exact measurable_prepareSplit.comp hstate
  | split =>
      dsimp only
      exact measurable_finishSplit.comp (hstate.prodMk hreply)
  | advance =>
      dsimp only
      have htile := (Measurable.of_discrete : Measurable PieceId.tile).comp hcursor
      have hactive := measurable_state_active.comp (measurable_physical_geometry.comp hphysical)
      have hmem := (htile.prodMk hactive) ((Set.to_countable
        {pair : PieceId × Finset PieceId | pair.1 ∈ pair.2}).measurableSet)
      apply Measurable.ite hmem
      · fun_prop
      · exact measurable_runtime_fail.comp (hstate.prodMk measurable_const)
  | success =>
      dsimp only
      exact hstate
  | failure reason =>
      dsimp only
      exact hstate

theorem measurable_step (origin horizon : ℕ) : Measurable
    (fun input : ConstructionRuntime.State × QueryMachine.Reply => step origin horizon input.1 input.2) := by
  simp only [step_eq_stepAtPhase]
  exact measurable_countable_cases (Input := RuntimeInput) (Output := ConstructionRuntime.State) (fun input => input.1.phase)
    (fun phase input => stepAtPhase origin horizon phase input.1 input.2)
    (measurable_runtime_phase.comp measurable_fst) (measurable_stepAtPhase origin horizon)

theorem measurable_run (origin horizon steps : ℕ) : Measurable (run origin horizon steps) :=
  QueryMachine.measurable_machineState (initial origin) command (step origin horizon)
    measurable_command (measurable_step origin horizon) steps

def runtimePolicy (origin horizon : ℕ) : AdaptiveQueries.Policy :=
  QueryMachine.policy (QueryMachine.stateDecision (initial origin) command (step origin horizon))

theorem runtimePolicy_fresh (origin horizon time : ℕ) :
    AdaptiveQueries.FreshAt (runtimePolicy origin horizon) time :=
  QueryMachine.policy_fresh _ time

theorem run_indep_nextMark (origin horizon time : ℕ) :
    ProbabilityTheory.IndepFun (run origin horizon time)
      (AdaptiveQueries.nextMark (runtimePolicy origin horizon) time) AdaptiveQueries.sampleLaw :=
  QueryMachine.machineState_indep_nextMark (initial origin) command (step origin horizon)
    measurable_command (measurable_step origin horizon) time

end

end TailPacking.ConstructionRuntimeMeasurability
