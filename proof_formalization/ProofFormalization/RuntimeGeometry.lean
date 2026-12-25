import ProofFormalization.ConstructionRuntime
import ProofFormalization.AutomaticJobCreation
import ProofFormalization.RowEquivalence
import ProofFormalization.EndpointCounterSteps

/-!
# The actual runtime's geometric state and cumulative budgets

The auxiliary certificate starts from the real initial runtime and is updated
for its real operations. Its counter identities are initialized and preserved;
no total budget is postulated as part of a row-readiness condition.
-/

namespace TailPacking.RuntimeGeometry

open PackingState Scheduling EndpointForest PhysicalBudgets

noncomputable section

structure Certificate (m : ℕ) (a : ℝ) (runtime : ConstructionRuntime.State) where
  data : PhysicalBudgets.Data
  forest : EndpointForest.Forest
  core : runtime.physical.Core m
  trace : PhysicalBudgets.Trace m a runtime.physical data
  execution : AccountedExecution (Physical.State.initial m).geometry runtime.physical.geometry forest
  mapping : WaitingMap runtime.physical.geometry forest
  ordinary_eq : ordinaryHeight forest = data.totalHeight
  cut_eq : runtime.cutHeight = cutSum forest
  boundary_eq : runtime.endpointBoundary = bornSemiperimeter forest

def initial_certificate (m : ℕ) (a : ℝ) : Certificate m a (ConstructionRuntime.initial m) :=
  ⟨Data.empty, [], Physical.State.initial_core m, .initial, .initial,
    WaitingMap.initial _ _, by simp [ordinaryHeight, Data.empty, Data.totalHeight], rfl, rfl⟩

theorem Certificate.raw_bounds {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (hm : 1 ≤ m) (ha : 0 < a) :
    runtime.cutHeight ≤ 18 * GlobalBudgets.ordinaryHeightEnvelope (a / 2) (3 / 2) m ∧
      runtime.endpointBoundary ≤ 55 * GlobalBudgets.ordinaryHeightEnvelope (a / 2) (3 / 2) m := by
  have hheight := certificate.ordinary_eq.trans_le (certificate.trace.ordinary_height_bound hm ha)
  rw [certificate.cut_eq, certificate.boundary_eq]
  exact ⟨(forest_budgets certificate.forest).1.trans (mul_le_mul_of_nonneg_left hheight (by norm_num)),
    (forest_budgets certificate.forest).2.trans (mul_le_mul_of_nonneg_left hheight (by norm_num))⟩

theorem eventually_raw_budgets (a : ℝ) (ha : 0 < a) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ runtime, Certificate m a runtime →
      runtime.cutHeight < Reservoir.endpointBudget / 2 ∧
      runtime.endpointBoundary < Reservoir.endpointBudget / 2 := by
  obtain ⟨m₀, hm₀, hsmall⟩ := GlobalBudgets.eventually_endpoint_budget_small (a / 2) (3 / 2)
  refine ⟨m₀, hm₀, ?_⟩
  intro m hm runtime certificate
  have hbound := certificate.raw_bounds (hm₀.trans hm) ha
  have hsmallNow := hsmall m hm
  have henv : 0 ≤ GlobalBudgets.ordinaryHeightEnvelope (a / 2) (3 / 2) m := by
    unfold GlobalBudgets.ordinaryHeightEnvelope
    positivity
  constructor <;> linarith [hbound.1, hbound.2]

inductive RowReady (m : ℕ) (a : ℝ) (runtime : ConstructionRuntime.State)
    (row : RowOperation.PrescribedRow) : Prop
  | inherited (key : PieceId) (hparent : runtime.parent = some key) (hjob : key.IsJob)
      (hactive : key ∈ runtime.physical.geometry.active) (indices : Finset ℕ)
      (hassigned : (runtime.physical.registry.records key).assignment = some indices)
      (hchecked : CheckedRows.checkRow (runtime.physical.geometry.rectangles key).longSide
        (runtime.physical.geometry.rectangles key).shortSide indices = some row) : RowReady m a runtime row
  | main (hparent : runtime.parent = none) (hprimary : PieceId.primary ∈ runtime.physical.geometry.active)
      (batch : MainRows.MainRowBatch {i | runtime.physical.labels i = .main} m runtime.physical.cursor a
        (runtime.physical.geometry.rectangles .primary).shortSide)
      (U : ℝ) (hUlower : 1 + MainRows.heightMargin (runtime.physical.cursor : ℝ) ≤ U)
      (hUupper : U ≤ 11 / 10 - MainRows.heightMargin (runtime.physical.cursor : ℝ))
      (hfit : MainRows.markedHeight (runtime.physical.cursor : ℝ) U ≤
        (runtime.physical.geometry.rectangles .primary).longSide)
      (hbefore : ∀ i ∈ runtime.physical.mainReserved, i < runtime.physical.cursor)
      (hagrees : RowOperation.PrescribedRow.PrefixEq row (batch.toPrescribedRow hUlower hUupper))
      (hnext : runtime.selectedNext = batch.indices batch.selection.count) : RowReady m a runtime row

theorem checked_assignment_eq {m : ℕ} {state : Physical.State} (core : state.Core m)
    (hN : AutomaticJobCreation.threshold ≤ state.cursor) (key : PieceId) (hjob : key.IsJob)
    (hactive : key ∈ state.geometry.active) (indices : Finset ℕ)
    (hassigned : (state.registry.records key).assignment = some indices)
    (row : RowOperation.PrescribedRow)
    (hchecked : CheckedRows.checkRow (state.geometry.rectangles key).longSide
      (state.geometry.rectangles key).shortSide indices = some row) :
    row = RowOperation.PrescribedRow.ofProcessed
      (AutomaticJobCreation.materializeAssignment core hN key hjob hactive indices hassigned) := by
  have hp := (core.waiting key hjob).1.mp hactive
  have hd := (core.waiting key hjob).2 hactive
  have conditions := AutomaticJobCreation.assigned_parent_conditions core hN key hjob hactive
  have hc := CheckedRows.checkRow_allocatedRow (core.valid_records key hp.1) hassigned conditions.1 conditions.2
  have he : CheckedRows.checkRow (state.registry.records key).width
      (state.registry.records key).height indices =
      CheckedRows.checkRow (state.geometry.rectangles key).longSide
        (state.geometry.rectangles key).shortSide indices := by rw [hd.1, hd.2]
  exact Option.some.inj (hchecked.symm.trans (he.symm.trans hc))

theorem finishSplit_inherited (runtime : ConstructionRuntime.State) (row : RowOperation.PrescribedRow)
    (hrow : runtime.row = some row) (key : PieceId) (hparent : runtime.parent = some key) (mark : ℝ) :
    ConstructionRuntime.finishSplit runtime mark =
      { runtime with
        phase := .advance
        physical := runtime.physical.commitInherited key row (ConstructionRuntime.splitMark mark)
          (by have := ConstructionRuntime.splitMark_bounds mark; linarith)
          (by have := ConstructionRuntime.splitMark_bounds mark; linarith)
        cutHeight := runtime.cutHeight + row.H
        endpointBoundary := runtime.endpointBoundary + (2 * row.H + row.endpoint) } := by
  simp only [ConstructionRuntime.finishSplit, hrow, hparent]

theorem finishSplit_main (runtime : ConstructionRuntime.State) (row : RowOperation.PrescribedRow)
    (hrow : runtime.row = some row) (hparent : runtime.parent = none)
    (hfit : row.H ≤ (runtime.physical.geometry.rectangles .primary).longSide) (mark : ℝ) :
    ConstructionRuntime.finishSplit runtime mark =
      { runtime with
        phase := .advance
        physical := runtime.physical.commitMain row hfit (ConstructionRuntime.splitMark mark)
          (by have := ConstructionRuntime.splitMark_bounds mark; linarith)
          (by have := ConstructionRuntime.splitMark_bounds mark; linarith) runtime.selectedNext
        cutHeight := runtime.cutHeight + row.H
        endpointBoundary := runtime.endpointBoundary + (2 * row.H + row.endpoint) } := by
  simp only [ConstructionRuntime.finishSplit, hrow, hparent, dif_pos hfit]


theorem Certificate.finish_processed {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (hm : 1 ≤ m)
    (hN : AutomaticJobCreation.threshold ≤ runtime.physical.cursor)
    (key : PieceId) (hjob : key.IsJob) (hactive : key ∈ runtime.physical.geometry.active)
    (row : RowPacking.ProcessedRow)
    (hrow : runtime.row = some (.ofProcessed row)) (hparent : runtime.parent = some key)
    (hassigned : (runtime.physical.registry.records key).assignment = some (rowMembers (.ofProcessed row)))
    (hwidth : row.W = (runtime.physical.geometry.rectangles key).longSide)
    (hheight : row.H = (runtime.physical.geometry.rectangles key).shortSide) (mark : ℝ) :
    Nonempty (Certificate m a (ConstructionRuntime.finishSplit runtime mark)) := by
  let theta := ConstructionRuntime.splitMark mark
  have ht := ConstructionRuntime.splitMark_bounds mark
  have hcore := (AutomaticJobCreation.commitInherited_automatic certificate.core hm hN key hjob hactive
    row hassigned hwidth hheight theta ht.1 ht.2).1
  have hfresh := inherited_indices_fresh certificate.core key hjob hactive (.ofProcessed row) hassigned
  rw [finishSplit_inherited runtime (.ofProcessed row) hrow key hparent mark]
  cases key with
  | primary => simp [PieceId.IsJob] at hjob
  | tile i => simp [PieceId.IsJob] at hjob
  | principal source =>
      have hreserve : (1 / 8 : ℝ) * row.H ^ (5 / 4 : ℝ) ≤ row.endpoint := by
        have h := row.endpoint_reserve
        linarith
      obtain ⟨hexec, ⟨hmap⟩⟩ := process_principal certificate.execution certificate.mapping
        certificate.core.source_tracked runtime.physical.registry.registered source hactive
        (.ofProcessed row) theta ht.1 ht.2 hwidth hheight hreserve row.endpoint_small hfresh
      have hcounters := append_ordinary_counters certificate.forest (.ofProcessed row) theta
        hreserve row.endpoint_small ht.1 ht.2
      refine ⟨⟨certificate.data.addPrincipal source row.H, _, hcore,
        Trace.principal certificate.trace certificate.core source hactive row hassigned hwidth hheight
          theta ht.1 ht.2, hexec, hmap, ?_, ?_, ?_⟩⟩
      · rw [Data.totalHeight_addPrincipal _ _ _
          (certificate.trace.statistics.principal_fresh certificate.core source hactive)]
        exact hcounters.1.trans (congrArg (fun h => h + row.H) certificate.ordinary_eq)
      · exact (congrArg (fun h => h + row.H) certificate.cut_eq).trans hcounters.2.1.symm
      · exact (congrArg (fun h => h + (2 * row.H + row.endpoint)) certificate.boundary_eq).trans
          hcounters.2.2.symm
  | endpoint parentId =>
      obtain ⟨forest, hexec, ⟨hmap⟩, hordinary, hcut, hboundary⟩ := process_endpoint_counters
        certificate.execution certificate.mapping certificate.core.source_tracked
        runtime.physical.registry.registered parentId hactive row theta ht.1 ht.2 hwidth hheight hfresh
      exact ⟨⟨certificate.data, forest, hcore,
        Trace.endpoint certificate.trace certificate.core parentId hactive row hassigned hwidth hheight
          theta ht.1 ht.2, hexec, hmap, hordinary.trans certificate.ordinary_eq,
        (congrArg (fun h => h + row.H) certificate.cut_eq).trans hcut.symm,
        (congrArg (fun h => h + (2 * row.H + row.endpoint)) certificate.boundary_eq).trans hboundary.symm⟩⟩


theorem Certificate.finish_main {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (hm : 1 ≤ m) (ha : 0 < a)
    (hN : AutomaticJobCreation.threshold ≤ runtime.physical.cursor)
    (row : RowOperation.PrescribedRow) (hrow : runtime.row = some row)
    (hparent : runtime.parent = none) (hprimary : PieceId.primary ∈ runtime.physical.geometry.active)
    (batch : MainRows.MainRowBatch {i | runtime.physical.labels i = .main} m runtime.physical.cursor a
      (runtime.physical.geometry.rectangles .primary).shortSide)
    (U : ℝ) (hUlower : 1 + MainRows.heightMargin (runtime.physical.cursor : ℝ) ≤ U)
    (hUupper : U ≤ 11 / 10 - MainRows.heightMargin (runtime.physical.cursor : ℝ))
    (hfit : MainRows.markedHeight (runtime.physical.cursor : ℝ) U ≤
      (runtime.physical.geometry.rectangles .primary).longSide)
    (hbefore : ∀ i ∈ runtime.physical.mainReserved, i < runtime.physical.cursor)
    (hagrees : RowOperation.PrescribedRow.PrefixEq row (batch.toPrescribedRow hUlower hUupper))
    (hnext : runtime.selectedNext = batch.indices batch.selection.count) (mark : ℝ) :
    Nonempty (Certificate m a (ConstructionRuntime.finishSplit runtime mark)) := by
  let canonical := batch.toPrescribedRow hUlower hUupper
  let theta := ConstructionRuntime.splitMark mark
  have ht := ConstructionRuntime.splitMark_bounds mark
  have hfitRow : row.H ≤ (runtime.physical.geometry.rectangles .primary).longSide :=
    hagrees.height.trans_le hfit
  have hphysical := Physical.State.commitMain_eq_of_prefix runtime.physical hagrees hfitRow hfit
    theta (by linarith) (by linarith) runtime.selectedNext
  have hruntime : ConstructionRuntime.finishSplit runtime mark =
      { runtime with
        phase := .advance
        physical := runtime.physical.commitMain canonical hfit theta (by linarith) (by linarith)
          (batch.indices batch.selection.count)
        cutHeight := runtime.cutHeight + canonical.H
        endpointBoundary := runtime.endpointBoundary + (2 * canonical.H + canonical.endpoint) } := by
    rw [finishSplit_main runtime row hrow hparent hfitRow mark]
    rw [hphysical]
    simp only [hagrees.height, hagrees.endpoint, hnext]
    rfl
  have hcore := (AutomaticJobCreation.commitMain_batch_automatic certificate.core hm hN hprimary batch
    hUlower hUupper le_rfl hfit hbefore theta ht.1 ht.2).1
  have htrace := certificate.trace.main_batch certificate.core hprimary batch hUlower hUupper
    le_rfl hfit hbefore theta ht.1 ht.2
  have hend := batch.marked_endpoint_bounds hUlower hUupper
  have hreserve : (1 / 8 : ℝ) * canonical.H ^ (5 / 4 : ℝ) ≤ canonical.endpoint := hend.1.le
  have hendpoint : canonical.endpoint ≤ (1 + Geometry.eta) * canonical.H := by
    have hH := canonical.height_pos
    have he : canonical.endpoint < canonical.H := hend.2
    norm_num [Geometry.eta]
    linarith
  have hfresh : ∀ j < canonical.demand, PieceId.tile (canonical.indices j) ∉ runtime.physical.geometry.active := by
    intro j hj
    have hjmem : batch.indices j ∈ batch.members :=
      Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    have hbound := batch.member_bounds hjmem
    have hfuture : runtime.physical.cursor ≤ batch.indices j := by exact_mod_cast hbound.1
    exact Registry.future_main_tiles_fresh certificate.core.labels_respected certificate.core.materialized_sources
      hbefore hfuture hbound.2.1
  obtain ⟨hexec, ⟨hmap⟩⟩ := process_main certificate.execution certificate.mapping
    certificate.core.source_tracked runtime.physical.registry.registered hprimary canonical hfit theta
    ht.1 ht.2 rfl hreserve hendpoint hfresh
  have hcounters := append_ordinary_counters certificate.forest canonical theta hreserve hendpoint ht.1 ht.2
  have hfreshRecord := certificate.trace.statistics.main_fresh ha canonical runtime.physical.cursor
    (mainBound_of_batch batch hUlower hUupper) hfresh
  rw [hruntime]
  refine ⟨⟨certificate.data.addMain (mainRecord canonical runtime.physical.cursor), _, hcore,
    htrace, hexec, hmap, ?_, ?_, ?_⟩⟩
  · rw [Data.totalHeight_addMain _ _ hfreshRecord]
    exact hcounters.1.trans (congrArg (fun h => h + canonical.H) certificate.ordinary_eq)
  · exact (congrArg (fun h => h + canonical.H) certificate.cut_eq).trans hcounters.2.1.symm
  · exact (congrArg (fun h => h + (2 * canonical.H + canonical.endpoint)) certificate.boundary_eq).trans
      hcounters.2.2.symm

/-- The checker row is connected to the genuine allocated or greedy row;
all geometric, registry, and cumulative-account invariants survive the actual command. -/
theorem Certificate.finish_ready {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (hm : 1 ≤ m) (ha : 0 < a)
    (hN : AutomaticJobCreation.threshold ≤ runtime.physical.cursor)
    (row : RowOperation.PrescribedRow) (hrow : runtime.row = some row)
    (ready : RowReady m a runtime row) (mark : ℝ) :
    Nonempty (Certificate m a (ConstructionRuntime.finishSplit runtime mark)) := by
  cases ready with
  | inherited key hparent hjob hactive indices hassigned hchecked =>
      let processed := AutomaticJobCreation.materializeAssignment certificate.core hN key hjob hactive indices hassigned
      have heq := checked_assignment_eq certificate.core hN key hjob hactive indices hassigned row hchecked
      have hspec := AutomaticJobCreation.materializeAssignment_spec certificate.core hN key hjob hactive indices hassigned
      have hassignedRow : (runtime.physical.registry.records key).assignment = some (rowMembers (.ofProcessed processed)) :=
        hspec.2.2.symm ▸ hassigned
      exact certificate.finish_processed hm hN key hjob hactive processed (hrow.trans (congrArg some heq))
        hparent hassignedRow hspec.1 hspec.2.1 mark
  | main hparent hprimary batch U hUlower hUupper hfit hbefore hagrees hnext =>
      exact certificate.finish_main hm ha hN row hrow hparent hprimary batch U hUlower hUupper hfit hbefore hagrees hnext mark


theorem RowReady.finish_values {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    {row : RowOperation.PrescribedRow} (ready : RowReady m a runtime row)
    (hrow : runtime.row = some row) (mark : ℝ) :
    (ConstructionRuntime.finishSplit runtime mark).phase = .advance ∧
      (ConstructionRuntime.finishSplit runtime mark).cutHeight = runtime.cutHeight + row.H ∧
      (ConstructionRuntime.finishSplit runtime mark).endpointBoundary =
        runtime.endpointBoundary + (2 * row.H + row.endpoint) := by
  cases ready with
  | inherited key hparent hjob hactive indices hassigned hchecked =>
      rw [finishSplit_inherited runtime row hrow key hparent mark]
      exact ⟨rfl, rfl, rfl⟩
  | main hparent hprimary batch U hUlower hUupper hfit hbefore hagrees hnext =>
      rw [finishSplit_main runtime row hrow hparent (hagrees.height.trans_le hfit) mark]
      exact ⟨rfl, rfl, rfl⟩

/-- The budget tests before requesting a split mark are automatically passed
for any genuinely ready row once the starting index is uniformly large.
The bound is obtained from the actual next geometric trace, not assumed. -/
theorem eventually_prepareSplit_succeeds (a : ℝ) (ha : 0 < a) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ runtime,
      Certificate m a runtime → ∀ row, runtime.row = some row → RowReady m a runtime row →
      ConstructionRuntime.prepareSplit runtime = { runtime with phase := .split } := by
  obtain ⟨b, hb, hbudgets⟩ := eventually_raw_budgets a ha
  refine ⟨max b AutomaticJobCreation.threshold, hb.trans (le_max_left _ _), ?_⟩
  intro m hm runtime certificate row hrow ready
  have hbm : b ≤ m := (le_max_left _ _).trans hm
  have hN : AutomaticJobCreation.threshold ≤ runtime.physical.cursor :=
    (le_max_right _ _).trans (hm.trans certificate.core.cursor_lower)
  obtain ⟨afterCertificate⟩ := certificate.finish_ready (hb.trans hbm) ha hN row hrow ready 0
  have hbounds := hbudgets m hbm _ afterCertificate
  have hvalues := ready.finish_values hrow 0
  rw [hvalues.2.1, hvalues.2.2] at hbounds
  have hPi : (0 : ℝ) < Reservoir.endpointBudget := by norm_num [Reservoir.endpointBudget]
  have hcut : ¬ runtime.cutHeight + row.H > Reservoir.endpointBudget := by linarith [hbounds.1]
  have hboundary : ¬ runtime.endpointBoundary + (2 * row.H + row.endpoint) > Reservoir.endpointBudget := by
    linarith [hbounds.2]
  simp only [ConstructionRuntime.prepareSplit, hrow, if_neg hcut, if_neg hboundary]

/-- Changes only to control state preserve the geometric certificate. -/
def Certificate.transport {m : ℕ} {a : ℝ} {before after : ConstructionRuntime.State}
    (certificate : Certificate m a before) (hphysical : after.physical = before.physical)
    (hcut : after.cutHeight = before.cutHeight)
    (hboundary : after.endpointBoundary = before.endpointBoundary) : Certificate m a after where
  data := certificate.data
  forest := certificate.forest
  core := hphysical ▸ certificate.core
  trace := hphysical ▸ certificate.trace
  execution := congrArg Physical.State.geometry hphysical ▸ certificate.execution
  mapping := congrArg Physical.State.geometry hphysical ▸ certificate.mapping
  ordinary_eq := certificate.ordinary_eq
  cut_eq := hcut.trans certificate.cut_eq
  boundary_eq := hboundary.trans certificate.boundary_eq

/-- The actual inherited-row selection succeeds automatically from a live
assigned job. The retained-window scale and natural width needed by the
checker are supplied by the previously proved geometric invariants. -/
theorem Certificate.chooseInherited_ready {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime)
    (hN : AutomaticJobCreation.threshold ≤ runtime.physical.cursor)
    (key : PieceId) (hjob : key.IsJob) (hactive : key ∈ runtime.physical.geometry.active)
    (indices : Finset ℕ) (hassigned : (runtime.physical.registry.records key).assignment = some indices) :
    ∃ row, (ConstructionRuntime.chooseInherited runtime key).row = some row ∧
      (ConstructionRuntime.chooseInherited runtime key).phase = .prepareSplit ∧
      Nonempty (Certificate m a (ConstructionRuntime.chooseInherited runtime key)) ∧
      RowReady m a (ConstructionRuntime.chooseInherited runtime key) row := by
  let processed := AutomaticJobCreation.materializeAssignment certificate.core hN key hjob hactive indices hassigned
  let row := RowOperation.PrescribedRow.ofProcessed processed
  have hp := (certificate.core.waiting key hjob).1.mp hactive
  have hd := (certificate.core.waiting key hjob).2 hactive
  have conditions := AutomaticJobCreation.assigned_parent_conditions certificate.core hN key hjob hactive
  have hc := CheckedRows.checkRow_allocatedRow (certificate.core.valid_records key hp.1)
    hassigned conditions.1 conditions.2
  have he : CheckedRows.checkRow (runtime.physical.registry.records key).width
      (runtime.physical.registry.records key).height indices =
      CheckedRows.checkRow (runtime.physical.geometry.rectangles key).longSide
        (runtime.physical.geometry.rectangles key).shortSide indices := by rw [hd.1, hd.2]
  have hchecked : CheckedRows.checkRow (runtime.physical.geometry.rectangles key).longSide
      (runtime.physical.geometry.rectangles key).shortSide indices = some row := he.symm.trans hc
  have hruntime : ConstructionRuntime.chooseInherited runtime key =
      { runtime with phase := .prepareSplit, row := some row, parent := some key } := by
    simp only [ConstructionRuntime.chooseInherited, hassigned, hchecked]
  rw [hruntime]
  exact ⟨row, rfl, rfl, ⟨certificate.transport rfl rfl rfl⟩,
    .inherited key rfl hjob hactive indices hassigned hchecked⟩

end

end TailPacking.RuntimeGeometry
