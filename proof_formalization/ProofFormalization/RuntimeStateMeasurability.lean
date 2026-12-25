import ProofFormalization.ConstructionRuntime
import ProofFormalization.PhysicalMeasurability
import Mathlib.Tactic.DeriveCountable

/-! Natural measurable structures for the actual total construction runtime. -/

namespace TailPacking.ConstructionRuntimeMeasurability

open Set MeasureTheory PackingState Scheduling ConstructionRuntime
  ProtocolMeasurability PhysicalMeasurability CheckedRows

noncomputable section

set_option maxHeartbeats 1000000

deriving instance Countable for Failure

deriving instance Countable for Phase

instance failure_measurableSpace : MeasurableSpace Failure := ⊤
instance phase_measurableSpace : MeasurableSpace Phase := ⊤
instance optionalFailure_measurableSpace : MeasurableSpace (Option Failure) := ⊤
instance optionalPiece_measurableSpace : MeasurableSpace (Option PieceId) := ⊤
instance pieceList_measurableSpace : MeasurableSpace (List PieceId) := ⊤

def snapshotCoordinates (snapshot : BinSnapshot) : Registry × (PieceId → ℝ) × ℝ :=
  (snapshot.registry, snapshot.marks, snapshot.permutationMark)

instance snapshot_measurableSpace : MeasurableSpace BinSnapshot :=
  MeasurableSpace.comap snapshotCoordinates inferInstance

instance optionalSnapshot_measurableSpace : MeasurableSpace (Option BinSnapshot) :=
  MeasurableSpace.comap (Equiv.optionEquivSumPUnit.{0, 0} BinSnapshot)
    (inferInstance : MeasurableSpace (BinSnapshot ⊕ PUnit))

theorem snapshotCoordinates_injective : Function.Injective snapshotCoordinates := by
  intro left right heq
  cases left
  cases right
  simp only [snapshotCoordinates, Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  rfl

@[fun_prop] theorem measurable_snapshotCoordinates : Measurable snapshotCoordinates := comap_measurable _
@[fun_prop] theorem measurable_snapshot_registry : Measurable BinSnapshot.registry := measurable_snapshotCoordinates.fst
@[fun_prop] theorem measurable_snapshot_marks : Measurable BinSnapshot.marks := measurable_snapshotCoordinates.snd.fst
@[fun_prop] theorem measurable_snapshot_permutationMark : Measurable BinSnapshot.permutationMark := measurable_snapshotCoordinates.snd.snd

@[fun_prop] theorem measurable_snapshot_mk {Input : Type*} [MeasurableSpace Input]
    (registry : Input → Registry) (marks : Input → PieceId → ℝ) (permutationMark : Input → ℝ)
    (hr : Measurable registry) (hm : Measurable marks) (hp : Measurable permutationMark) :
    Measurable (fun input => BinSnapshot.mk (registry input) (marks input) (permutationMark input)) :=
  measurable_comap_iff.mpr (hr.prodMk (hm.prodMk hp))

@[fun_prop] theorem measurable_optionalSnapshot_some : Measurable (some : BinSnapshot → Option BinSnapshot) :=
  measurable_comap_iff.mpr measurable_inl

def runtimeCoordinates (state : ConstructionRuntime.State) :
    Physical.State × Phase × Finset ℕ × (ℕ → Option Failure) × (ℕ → Option BinSnapshot) × ℕ × Registry × List PieceId × (PieceId → ℝ) × List PieceId × Finset ℕ × ℕ × Option RowOperation.PrescribedRow × Option PieceId × ℝ × ℝ :=
  (state.physical, state.phase, state.cached, state.bad, state.snapshots, state.currentBin, state.poolRegistry, state.quotaQueue, state.quotaMarks, state.allocationQueue, state.selected, state.selectedNext, state.row, state.parent, state.cutHeight, state.endpointBoundary)

instance runtimeState_measurableSpace : MeasurableSpace ConstructionRuntime.State :=
  MeasurableSpace.comap runtimeCoordinates inferInstance

theorem runtimeCoordinates_injective : Function.Injective runtimeCoordinates := by
  intro left right heq
  cases left
  cases right
  simp only [runtimeCoordinates, Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
  rfl

@[fun_prop] theorem measurable_runtimeCoordinates : Measurable runtimeCoordinates := comap_measurable _
@[fun_prop] theorem measurable_runtime_physical : Measurable ConstructionRuntime.State.physical := measurable_runtimeCoordinates.fst
@[fun_prop] theorem measurable_runtime_phase : Measurable ConstructionRuntime.State.phase := measurable_runtimeCoordinates.snd.fst
@[fun_prop] theorem measurable_runtime_cached : Measurable ConstructionRuntime.State.cached := measurable_runtimeCoordinates.snd.snd.fst
@[fun_prop] theorem measurable_runtime_bad : Measurable ConstructionRuntime.State.bad := measurable_runtimeCoordinates.snd.snd.snd.fst
@[fun_prop] theorem measurable_runtime_snapshots : Measurable ConstructionRuntime.State.snapshots := measurable_runtimeCoordinates.snd.snd.snd.snd.fst
@[fun_prop] theorem measurable_runtime_currentBin : Measurable ConstructionRuntime.State.currentBin := measurable_runtimeCoordinates.snd.snd.snd.snd.snd.fst
@[fun_prop] theorem measurable_runtime_poolRegistry : Measurable ConstructionRuntime.State.poolRegistry := measurable_runtimeCoordinates.snd.snd.snd.snd.snd.snd.fst
@[fun_prop] theorem measurable_runtime_quotaQueue : Measurable ConstructionRuntime.State.quotaQueue := measurable_runtimeCoordinates.snd.snd.snd.snd.snd.snd.snd.fst
@[fun_prop] theorem measurable_runtime_quotaMarks : Measurable ConstructionRuntime.State.quotaMarks := measurable_runtimeCoordinates.snd.snd.snd.snd.snd.snd.snd.snd.fst
@[fun_prop] theorem measurable_runtime_allocationQueue : Measurable ConstructionRuntime.State.allocationQueue := measurable_runtimeCoordinates.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
@[fun_prop] theorem measurable_runtime_selected : Measurable ConstructionRuntime.State.selected := measurable_runtimeCoordinates.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
@[fun_prop] theorem measurable_runtime_selectedNext : Measurable ConstructionRuntime.State.selectedNext := measurable_runtimeCoordinates.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
@[fun_prop] theorem measurable_runtime_row : Measurable ConstructionRuntime.State.row := measurable_runtimeCoordinates.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
@[fun_prop] theorem measurable_runtime_parent : Measurable ConstructionRuntime.State.parent := measurable_runtimeCoordinates.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
@[fun_prop] theorem measurable_runtime_cutHeight : Measurable ConstructionRuntime.State.cutHeight := measurable_runtimeCoordinates.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
@[fun_prop] theorem measurable_runtime_endpointBoundary : Measurable ConstructionRuntime.State.endpointBoundary := measurable_runtimeCoordinates.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd

@[fun_prop] theorem measurable_runtime_mk {Input : Type*} [MeasurableSpace Input]
    (physical : Input → Physical.State)
    (phase : Input → Phase)
    (cached : Input → Finset ℕ)
    (bad : Input → ℕ → Option Failure)
    (snapshots : Input → ℕ → Option BinSnapshot)
    (currentBin : Input → ℕ)
    (poolRegistry : Input → Registry)
    (quotaQueue : Input → List PieceId)
    (quotaMarks : Input → PieceId → ℝ)
    (allocationQueue : Input → List PieceId)
    (selected : Input → Finset ℕ)
    (selectedNext : Input → ℕ)
    (row : Input → Option RowOperation.PrescribedRow)
    (parent : Input → Option PieceId)
    (cutHeight : Input → ℝ)
    (endpointBoundary : Input → ℝ)
    (h_physical : Measurable physical)
    (h_phase : Measurable phase)
    (h_cached : Measurable cached)
    (h_bad : Measurable bad)
    (h_snapshots : Measurable snapshots)
    (h_currentBin : Measurable currentBin)
    (h_poolRegistry : Measurable poolRegistry)
    (h_quotaQueue : Measurable quotaQueue)
    (h_quotaMarks : Measurable quotaMarks)
    (h_allocationQueue : Measurable allocationQueue)
    (h_selected : Measurable selected)
    (h_selectedNext : Measurable selectedNext)
    (h_row : Measurable row)
    (h_parent : Measurable parent)
    (h_cutHeight : Measurable cutHeight)
    (h_endpointBoundary : Measurable endpointBoundary)
    : Measurable (fun input => ConstructionRuntime.State.mk
      (physical input) (phase input) (cached input) (bad input) (snapshots input) (currentBin input) (poolRegistry input) (quotaQueue input) (quotaMarks input) (allocationQueue input) (selected input) (selectedNext input) (row input) (parent input) (cutHeight input) (endpointBoundary input)) :=
  measurable_comap_iff.mpr (h_physical.prodMk (h_phase.prodMk (h_cached.prodMk (h_bad.prodMk (h_snapshots.prodMk (h_currentBin.prodMk (h_poolRegistry.prodMk (h_quotaQueue.prodMk (h_quotaMarks.prodMk (h_allocationQueue.prodMk (h_selected.prodMk (h_selectedNext.prodMk (h_row.prodMk (h_parent.prodMk (h_cutHeight.prodMk h_endpointBoundary)))))))))))))))

theorem measurable_countable_cases {Input Output Key : Type*}
    [MeasurableSpace Input] [MeasurableSpace Output] [MeasurableSpace Key]
    [MeasurableSingletonClass Key] [Countable Key]
    (key : Input → Key) (branches : Key → Input → Output)
    (hk : Measurable key) (hb : ∀ value, Measurable (branches value)) :
    Measurable (fun input => branches (key input) input) := by
  have h : Measurable (fun pair : Key × Input => branches pair.1 pair.2) :=
    measurable_from_prod_countable_right hb
  exact h.comp (hk.prodMk measurable_id)

@[fun_prop] theorem measurable_function_update {Key Value : Type*}
    [MeasurableSpace Key] [MeasurableSingletonClass Key] [DecidableEq Key] [MeasurableSpace Value] :
    Measurable (fun input : (Key → Value) × Key × Value => Function.update input.1 input.2.1 input.2.2) :=
  measurable_dynamic_update _ _ _ measurable_snd.fst measurable_fst measurable_snd.snd

@[fun_prop] theorem measurable_finset_insert {Key : Type*} [Countable Key] [DecidableEq Key]
    [MeasurableSpace Key] [MeasurableSingletonClass Key]
    [MeasurableSpace (Finset Key)] [MeasurableSingletonClass (Finset Key)] :
    Measurable (fun input : Key × Finset Key => insert input.1 input.2) := Measurable.of_discrete

theorem measurable_optionRow_match {Input Output : Type*} [MeasurableSpace Input] [MeasurableSpace Output]
    (row : Input → Option RowOperation.PrescribedRow) (onNone : Input → Output)
    (onSome : RowOperation.PrescribedRow × Input → Output)
    (hr : Measurable row) (hn : Measurable onNone) (hs : Measurable onSome) :
    Measurable (fun input => match row input with | none => onNone input | some value => onSome (value, input)) :=
  (measurable_optionalRow_cases onNone onSome hn hs).comp (hr.prodMk measurable_id)

theorem measurable_countable_option_match {Input Output Value : Type*}
    [MeasurableSpace Input] [MeasurableSpace Output] [Countable Value]
    [MeasurableSpace (Option Value)] [MeasurableSingletonClass (Option Value)]
    (key : Input → Option Value) (onNone : Input → Output) (onSome : Value → Input → Output)
    (hk : Measurable key)
    (hbranches : ∀ value, Measurable (fun input =>
      match value with | none => onNone input | some value => onSome value input)) :
    Measurable (fun input => match key input with | none => onNone input | some value => onSome value input) := by
  have h := measurable_countable_cases key
    (fun value input => match value with | none => onNone input | some value => onSome value input) hk
    (fun value => by
      cases value with
      | none => exact hbranches none
      | some value => exact hbranches (some value))
  exact h

theorem measurable_row_cases {Input Output : Type*} [MeasurableSpace Input] [MeasurableSpace Output]
    (row : Input → Option RowOperation.PrescribedRow) (onNone : Input → Output)
    (onSome : RowOperation.PrescribedRow → Input → Output)
    (hr : Measurable row) (hn : Measurable onNone)
    (hs : Measurable (fun pair : RowOperation.PrescribedRow × Input => onSome pair.1 pair.2)) :
    Measurable (fun input => match row input with | none => onNone input | some value => onSome value input) :=
  measurable_optionRow_match row onNone (fun pair => onSome pair.1 pair.2) hr hn hs

theorem measurable_countable_list_match {Input Output Value : Type*}
    [MeasurableSpace Input] [MeasurableSpace Output] [Countable Value]
    [MeasurableSpace (List Value)] [MeasurableSingletonClass (List Value)]
    (key : Input → List Value) (onNil : Input → Output) (onCons : Value → List Value → Input → Output)
    (hk : Measurable key)
    (hbranches : ∀ values, Measurable (fun input =>
      match values with | [] => onNil input | head :: tail => onCons head tail input)) :
    Measurable (fun input => match key input with | [] => onNil input | head :: tail => onCons head tail input) := by
  have h := measurable_countable_cases key
    (fun values input => match values with | [] => onNil input | head :: tail => onCons head tail input) hk
    (fun values => by
      cases values with
      | nil => exact hbranches []
      | cons head tail => exact hbranches (head :: tail))
  exact h

@[fun_prop] theorem measurable_reply_getD (fallback : ℝ) : Measurable
    (fun reply : QueryMachine.Reply => reply.getD fallback) := by
  have hencode : Measurable (Equiv.optionEquivSumPUnit.{0, 0} ℝ) := comap_measurable _
  have h := ((measurable_id : Measurable (id : ℝ → ℝ)).sumElim
    (measurable_const : Measurable (fun _ : PUnit => fallback))).comp hencode
  convert h using 1
  funext reply
  cases reply <;> rfl

@[fun_prop] theorem measurable_unitMark : Measurable unitMark := measurable_id.fract

@[fun_prop] theorem measurable_splitMark : Measurable splitMark :=
  measurable_const.add (measurable_unitMark.div_const 15)

@[fun_prop] theorem measurable_heightMark : Measurable (fun input : ℕ × ℝ => heightMark input.1 input.2) := by
  apply measurable_from_prod_countable_right
  intro first
  dsimp only [heightMark]
  exact measurable_const.add (measurable_const.mul measurable_unitMark)

@[fun_prop] theorem measurable_runtime_initial : Measurable ConstructionRuntime.initial := Measurable.of_discrete

@[fun_prop] theorem measurable_runtime_fail : Measurable
    (fun input : ConstructionRuntime.State × Failure => fail input.1 input.2) := by
  unfold fail
  fun_prop

theorem measurable_command : Measurable command := by
  have h : Measurable (fun input : Phase × ConstructionRuntime.State =>
      match input.1 with
      | .quota => input.2.quotaQueue.head?.map RuntimeKeys.quota
      | .permutation => some (RuntimeKeys.permutation input.2.currentBin)
      | .height => some (RuntimeKeys.mainHeight input.2.physical.cursor)
      | .split => some (RuntimeKeys.endpointSplit input.2.physical.cursor)
      | _ => none) := by
    apply measurable_from_prod_countable_right
    intro phase
    cases phase <;> dsimp only
    all_goals first
      | exact measurable_const
      | exact (Measurable.of_discrete : Measurable (fun queue : List PieceId => queue.head?.map RuntimeKeys.quota)).comp measurable_runtime_quotaQueue
      | exact (Measurable.of_discrete : Measurable (fun bin : ℕ => some (RuntimeKeys.permutation bin))).comp measurable_runtime_currentBin
      | exact (Measurable.of_discrete : Measurable (fun first : ℕ => some (RuntimeKeys.mainHeight first))).comp
          (measurable_physical_cursor.comp measurable_runtime_physical)
      | exact (Measurable.of_discrete : Measurable (fun first : ℕ => some (RuntimeKeys.endpointSplit first))).comp
          (measurable_physical_cursor.comp measurable_runtime_physical)
  exact h.comp (measurable_runtime_phase.prodMk measurable_id)

end

end TailPacking.ConstructionRuntimeMeasurability
