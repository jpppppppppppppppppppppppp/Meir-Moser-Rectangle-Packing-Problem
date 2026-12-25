import ProofFormalization.MainCommit
import ProofFormalization.MainSelectionMeasurability
import ProofFormalization.LabelCommit

/-! Natural measurable structures and genuine physical geometry transitions. -/

namespace TailPacking.PhysicalMeasurability

open Set MeasureTheory PackingState Scheduling ProtocolMeasurability CheckedRows

noncomputable section

set_option maxHeartbeats 1000000

def physicalCoordinates (state : Physical.State) :
    PackingState.State × Registry × (ℕ → IndexLabel) × Finset ℕ × ℕ × ℕ :=
  (state.geometry, state.registry, state.labels, state.mainReserved, state.cursor, state.nextMain)

instance physicalState_measurableSpace : MeasurableSpace Physical.State :=
  MeasurableSpace.comap physicalCoordinates inferInstance

theorem physicalCoordinates_injective : Function.Injective physicalCoordinates := by
  intro left right heq
  cases left
  cases right
  simp only [physicalCoordinates, Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
  rfl

@[fun_prop] theorem measurable_physicalCoordinates : Measurable physicalCoordinates := comap_measurable _
@[fun_prop] theorem measurable_physical_geometry : Measurable Physical.State.geometry := measurable_physicalCoordinates.fst
@[fun_prop] theorem measurable_physical_registry : Measurable Physical.State.registry := measurable_physicalCoordinates.snd.fst
@[fun_prop] theorem measurable_physical_labels : Measurable Physical.State.labels := measurable_physicalCoordinates.snd.snd.fst
@[fun_prop] theorem measurable_physical_mainReserved : Measurable Physical.State.mainReserved := measurable_physicalCoordinates.snd.snd.snd.fst
@[fun_prop] theorem measurable_physical_cursor : Measurable Physical.State.cursor := measurable_physicalCoordinates.snd.snd.snd.snd.fst
@[fun_prop] theorem measurable_physical_nextMain : Measurable Physical.State.nextMain := measurable_physicalCoordinates.snd.snd.snd.snd.snd

theorem measurable_physical_mk {Input : Type*} [MeasurableSpace Input]
    (geometry : Input → PackingState.State) (registry : Input → Registry)
    (labels : Input → ℕ → IndexLabel) (mainReserved : Input → Finset ℕ) (cursor nextMain : Input → ℕ)
    (hg : Measurable geometry) (hr : Measurable registry) (hl : Measurable labels)
    (hm : Measurable mainReserved) (hc : Measurable cursor) (hn : Measurable nextMain) :
    Measurable (fun input => Physical.State.mk (geometry input) (registry input) (labels input)
      (mainReserved input) (cursor input) (nextMain input)) :=
  measurable_comap_iff.mpr (hg.prodMk (hr.prodMk (hl.prodMk (hm.prodMk (hc.prodMk hn)))))

@[fun_prop] theorem measurable_physical_initial : Measurable Physical.State.initial := Measurable.of_discrete

@[fun_prop] theorem measurable_physical_advance : Measurable Physical.State.advance :=
  measurable_physical_mk _ _ _ _ _ _ measurable_physical_geometry measurable_physical_registry
    measurable_physical_labels measurable_physical_mainReserved
    (measurable_physical_cursor.add measurable_const) measurable_physical_nextMain

@[fun_prop] theorem measurable_rectangle_longOrientation : Measurable Rectangle.longOrientation := by
  classical
  change Measurable (fun rectangle : Rectangle => decide (rectangle.width < rectangle.height))
  have h : Measurable (fun rectangle : Rectangle => if rectangle.width < rectangle.height then true else false) :=
    Measurable.ite (measurableSet_lt measurable_rectangle_width measurable_rectangle_height)
      measurable_const measurable_const
  convert h using 1

@[fun_prop] theorem measurable_rectangle_shortOrientation : Measurable Rectangle.shortOrientation :=
  Measurable.of_discrete.comp measurable_rectangle_longOrientation

theorem measurable_rectangle_map {Input : Type*} [MeasurableSpace Input]
    (x y : Input → ℝ) (swapped : Input → Bool) (rectangle : Input → Rectangle)
    (hx : Measurable x) (hy : Measurable y) (hs : Measurable swapped) (hr : Measurable rectangle) :
    Measurable (fun input => (rectangle input).map (x input) (y input) (swapped input)) := by
  have hrect_x := measurable_rectangle_x.comp hr
  have hrect_y := measurable_rectangle_y.comp hr
  have hwidth := measurable_rectangle_width.comp hr
  have hheight := measurable_rectangle_height.comp hr
  exact Measurable.ite (hs (measurableSet_singleton true))
    (measurable_rectangle_mk _ _ _ _ _ _ (hx.add hrect_y) (hy.add hrect_x) hheight hwidth)
    (measurable_rectangle_mk _ _ _ _ _ _ (hx.add hrect_x) (hy.add hrect_y) hwidth hheight)

/-- Finite labels are genuinely countable, even when rectangle coordinates
vary continuously. The original arbitrary finite choice is therefore measurable. -/
theorem measurable_familyRectangles {Input Tag : Type*} [MeasurableSpace Input] [Fintype Tag]
    (state : Input → PackingState.State) (labels : Input → Tag → PieceId)
    (rectangles : Input → Tag → Rectangle)
    (hs : Measurable state) (hl : Measurable labels) (hr : Measurable rectangles) :
    Measurable (fun input => PackingState.State.familyRectangles (state input) (labels input) (rectangles input)) := by
  classical
  apply measurable_pi_lambda
  intro key
  have h : Measurable (fun pair : (Tag → PieceId) × ((Tag → Rectangle) × PackingState.State) =>
      PackingState.State.familyRectangles pair.2.2 pair.1 pair.2.1 key) := by
    apply measurable_from_prod_countable_right
    intro fixed
    by_cases hex : ∃ index, fixed index = key
    · simpa only [PackingState.State.familyRectangles, dif_pos hex] using
        (measurable_pi_apply hex.choose).comp measurable_fst
    · simpa only [PackingState.State.familyRectangles, dif_neg hex] using
        (measurable_pi_apply key).comp (measurable_state_rectangles.comp measurable_snd)
  exact h.comp (hl.prodMk (hr.prodMk hs))

theorem measurable_refineFamily {Input Tag : Type*} [MeasurableSpace Input] [Fintype Tag]
    (state : Input → PackingState.State) (parent : Input → PieceId) (labels : Input → Tag → PieceId)
    (rectangles : Input → Tag → Rectangle)
    (hs : Measurable state) (hp : Measurable parent) (hl : Measurable labels) (hr : Measurable rectangles) :
    Measurable (fun input => PackingState.State.refineFamily (state input) (parent input)
      (labels input) (rectangles input)) := by
  classical
  exact measurable_state_refine.comp (hs.prodMk (hp.prodMk
    (((Measurable.of_discrete : Measurable (fun labels : Tag → PieceId => Finset.univ.image labels)).comp hl).prodMk
      (measurable_familyRectangles state labels rectangles hs hl hr))))

/-- A countable measurable partition permits proving a function separately
on every exact value of a measurable discrete parameter. -/
theorem measurable_of_countable_fibers {Input Output Key : Type*}
    [MeasurableSpace Input] [MeasurableSpace Output] [Countable Key]
    [MeasurableSpace Key] [MeasurableSingletonClass Key]
    (f : Input → Output) (key : Input → Key) (hkey : Measurable key)
    (hf : ∀ value, Measurable (fun input : {input // key input = value} => f input.val)) : Measurable f := by
  intro target htarget
  have heq : f ⁻¹' target = ⋃ value, Subtype.val ''
      ((fun input : {input // key input = value} => f input.val) ⁻¹' target) := by
    ext input
    simp only [mem_preimage, mem_iUnion, mem_image]
    constructor
    · intro h
      exact ⟨key input, ⟨input, rfl⟩, h, rfl⟩
    · rintro ⟨value, witness, h, rfl⟩
      exact h
  rw [heq]
  apply MeasurableSet.iUnion
  intro value
  exact (hkey (measurableSet_singleton value)).subtype_image (hf value htarget)

def copyDemand (row : RowOperation.PrescribedRow) (count : ℕ) (hcount : row.demand = count) :
    RowOperation.PrescribedRow :=
  { row with
    demand := count
    indices_distinct := by rw [← hcount]; exact row.indices_distinct
    tile_height_upper := by rw [← hcount]; exact row.tile_height_upper
    width_fits := by rw [← hcount]; exact row.width_fits }

theorem copyDemand_eq (row : RowOperation.PrescribedRow) (count : ℕ) (hcount : row.demand = count) :
    copyDemand row count hcount = row := by
  subst count
  rfl

theorem measurable_rowOffset {Input : Type*} [MeasurableSpace Input]
    (row : Input → RowOperation.PrescribedRow) (hrow : Measurable row) (count : ℕ) :
    Measurable (fun input => RowPacking.rowOffset (fun index => tileWidth ((row input).indices index) false) count) := by
  apply Finset.measurable_sum
  intro index hindex
  exact (Measurable.of_discrete : Measurable (fun index : ℕ => tileWidth index false)).comp
    ((measurable_pi_apply index).comp (measurable_row_indices.comp hrow))

theorem measurable_row_localRectangle_fixed {Input : Type*} [MeasurableSpace Input]
    (row : Input → RowOperation.PrescribedRow) (hrow : Measurable row)
    (count : ℕ) (hcount : ∀ input, (row input).demand = count)
    (tag : (Fin count × Bool) ⊕ Unit) :
    Measurable (fun input => RowOperation.localRectangle (copyDemand (row input) count (hcount input)) tag) := by
  have hheight := measurable_row_height.comp hrow
  cases tag with
  | inl pair =>
      have hindex := (measurable_pi_apply pair.1.val).comp (measurable_row_indices.comp hrow)
      have hwidth := (Measurable.of_discrete : Measurable (fun index : ℕ => tileWidth index false)).comp hindex
      have htileHeight := (Measurable.of_discrete : Measurable (fun index : ℕ => tileHeight index false)).comp hindex
      have hoffset := measurable_rowOffset row hrow pair.1.val
      rcases pair with ⟨position, rotated⟩
      cases rotated
      · exact measurable_rectangle_mk _ _ _ _ _ _ hoffset measurable_const hwidth (hheight.sub htileHeight)
      · exact measurable_rectangle_mk _ _ _ _ _ _ hoffset (hheight.sub htileHeight) hwidth htileHeight
  | inr _ =>
      have hendpoint : Measurable (fun input =>
          (copyDemand (row input) count (hcount input)).endpoint) := by
        simpa only [copyDemand_eq] using measurable_row_endpoint.comp hrow
      exact measurable_rectangle_mk _ _ _ _ _ _ (measurable_rowOffset row hrow count)
        measurable_const hendpoint hheight

theorem measurable_row_labels_fixed {Input : Type*} [MeasurableSpace Input]
    (row : Input → RowOperation.PrescribedRow) (hrow : Measurable row)
    (count : ℕ) (hcount : ∀ input, (row input).demand = count)
    (endpoint : Input → ℕ) (hendpoint : Measurable endpoint) :
    Measurable (fun input (tag : (Fin count × Bool) ⊕ Unit) =>
      RowOperation.labels (copyDemand (row input) count (hcount input)) (endpoint input) tag) := by
  apply measurable_pi_lambda
  intro tag
  cases tag with
  | inl pair =>
      have hindex := (measurable_pi_apply pair.1.val).comp (measurable_row_indices.comp hrow)
      rcases pair with ⟨position, rotated⟩
      cases rotated
      · exact (Measurable.of_discrete : Measurable PieceId.principal).comp hindex
      · exact (Measurable.of_discrete : Measurable PieceId.tile).comp hindex
  | inr _ => exact (Measurable.of_discrete : Measurable PieceId.endpoint).comp hendpoint

theorem measurable_row_start_fixed {Input : Type*} [MeasurableSpace Input]
    (state : Input → PackingState.State) (parent : Input → PieceId)
    (row : Input → RowOperation.PrescribedRow) (count : ℕ) (hcount : ∀ input, (row input).demand = count)
    (x y : Input → ℝ) (swapped : Input → Bool) (endpoint : Input → ℕ)
    (hs : Measurable state) (hp : Measurable parent) (hr : Measurable row)
    (hx : Measurable x) (hy : Measurable y) (hswap : Measurable swapped) (he : Measurable endpoint) :
    Measurable (fun input => RowOperation.start (state input) (parent input) (row input)
      (x input) (y input) (swapped input) (endpoint input)) := by
  have hmapped : Measurable (fun input (tag : (Fin count × Bool) ⊕ Unit) => RowOperation.mappedRectangle
      (copyDemand (row input) count (hcount input)) (x input) (y input) (swapped input) tag) := by
    apply measurable_pi_lambda
    intro tag
    exact measurable_rectangle_map x y swapped _ hx hy hswap
      (measurable_row_localRectangle_fixed row hr count hcount tag)
  have h := measurable_refineFamily state parent _ _ hs hp
    (measurable_row_labels_fixed row hr count hcount endpoint he) hmapped
  change Measurable (fun input => RowOperation.start (state input) (parent input)
    (copyDemand (row input) count (hcount input)) (x input) (y input) (swapped input) (endpoint input)) at h
  simpa only [copyDemand_eq] using h

theorem measurable_row_start {Input : Type*} [MeasurableSpace Input]
    (state : Input → PackingState.State) (parent : Input → PieceId)
    (row : Input → RowOperation.PrescribedRow) (x y : Input → ℝ) (swapped : Input → Bool) (endpoint : Input → ℕ)
    (hs : Measurable state) (hp : Measurable parent) (hr : Measurable row)
    (hx : Measurable x) (hy : Measurable y) (hswap : Measurable swapped) (he : Measurable endpoint) :
    Measurable (fun input => RowOperation.start (state input) (parent input) (row input)
      (x input) (y input) (swapped input) (endpoint input)) := by
  apply measurable_of_countable_fibers _ (fun input => (row input).demand) (measurable_row_demand.comp hr)
  intro count
  exact measurable_row_start_fixed _ _ _ count (fun input => input.property) _ _ _ _
    (hs.comp measurable_subtype_coe) (hp.comp measurable_subtype_coe) (hr.comp measurable_subtype_coe)
    (hx.comp measurable_subtype_coe) (hy.comp measurable_subtype_coe)
    (hswap.comp measurable_subtype_coe) (he.comp measurable_subtype_coe)

theorem measurable_main_start_fixed {Input : Type*} [MeasurableSpace Input]
    (state : Input → PackingState.State) (row : Input → RowOperation.PrescribedRow)
    (count : ℕ) (hcount : ∀ input, (row input).demand = count)
    (longSide : Input → ℝ) (hfit : ∀ input, (row input).H ≤ longSide input)
    (x y : Input → ℝ) (swapped : Input → Bool) (endpoint : Input → ℕ)
    (hs : Measurable state) (hr : Measurable row) (hlong : Measurable longSide)
    (hx : Measurable x) (hy : Measurable y) (hswap : Measurable swapped) (he : Measurable endpoint) :
    Measurable (fun input => MainRowOperation.start (state input) (row input)
      (longSide input) (hfit input) (x input) (y input) (swapped input) (endpoint input)) := by
  have hlabels : Measurable (fun input (tag : ((Fin count × Bool) ⊕ Unit) ⊕ Unit) =>
      MainRowOperation.labels (copyDemand (row input) count (hcount input)) (endpoint input) tag) := by
    apply measurable_pi_lambda
    intro tag
    cases tag with
    | inl tag => exact (measurable_pi_apply tag).comp (measurable_row_labels_fixed row hr count hcount endpoint he)
    | inr _ => exact measurable_const
  have hmapped : Measurable (fun input (tag : ((Fin count × Bool) ⊕ Unit) ⊕ Unit) =>
      MainRowOperation.mappedRectangle (copyDemand (row input) count (hcount input))
        (longSide input) (hfit input) (x input) (y input) (swapped input) tag) := by
    apply measurable_pi_lambda
    intro tag
    apply measurable_rectangle_map x y swapped _ hx hy hswap
    cases tag with
    | inl tag => exact measurable_row_localRectangle_fixed row hr count hcount tag
    | inr _ =>
      have hcopy : Measurable (fun input => copyDemand (row input) count (hcount input)) := by
        simpa only [copyDemand_eq] using hr
      exact measurable_rectangle_mk _ _ _ _ _ _ measurable_const
        (measurable_row_height.comp hcopy) (measurable_row_width.comp hcopy)
        (hlong.sub (measurable_row_height.comp hcopy))
  have h := measurable_refineFamily state (fun _ => .primary) _ _ hs measurable_const hlabels hmapped
  change Measurable (fun input => MainRowOperation.start (state input)
    (copyDemand (row input) count (hcount input)) (longSide input) (hfit input)
      (x input) (y input) (swapped input) (endpoint input)) at h
  simpa only [copyDemand_eq] using h

theorem measurable_main_start {Input : Type*} [MeasurableSpace Input]
    (state : Input → PackingState.State) (row : Input → RowOperation.PrescribedRow)
    (longSide : Input → ℝ) (hfit : ∀ input, (row input).H ≤ longSide input)
    (x y : Input → ℝ) (swapped : Input → Bool) (endpoint : Input → ℕ)
    (hs : Measurable state) (hr : Measurable row) (hlong : Measurable longSide)
    (hx : Measurable x) (hy : Measurable y) (hswap : Measurable swapped) (he : Measurable endpoint) :
    Measurable (fun input => MainRowOperation.start (state input) (row input)
      (longSide input) (hfit input) (x input) (y input) (swapped input) (endpoint input)) := by
  apply measurable_of_countable_fibers _ (fun input => (row input).demand) (measurable_row_demand.comp hr)
  intro count
  exact measurable_main_start_fixed (Input := {input // (row input).demand = count})
    (fun input => state input.val) (fun input => row input.val) count (fun input => input.property)
    (fun input => longSide input.val) (fun input => hfit input.val)
    (fun input => x input.val) (fun input => y input.val) (fun input => swapped input.val)
    (fun input => endpoint input.val) (hs.comp measurable_subtype_coe) (hr.comp measurable_subtype_coe)
    (hlong.comp measurable_subtype_coe) (hx.comp measurable_subtype_coe) (hy.comp measurable_subtype_coe)
    (hswap.comp measurable_subtype_coe) (he.comp measurable_subtype_coe)

theorem measurable_endpoint_split {Input : Type*} [MeasurableSpace Input]
    (state : Input → PackingState.State) (parent : Input → PieceId) (height endpoint theta : Input → ℝ)
    (hheight : ∀ input, 0 ≤ height input) (hendpoint : ∀ input, 0 ≤ endpoint input)
    (hlower : ∀ input, 0 ≤ theta input) (hupper : ∀ input, theta input ≤ 1)
    (x y : Input → ℝ) (swapped : Input → Bool) (leftId rightId : Input → ℕ)
    (hs : Measurable state) (hp : Measurable parent) (hh : Measurable height)
    (he : Measurable endpoint) (ht : Measurable theta) (hx : Measurable x) (hy : Measurable y)
    (hswap : Measurable swapped) (hl : Measurable leftId) (hr : Measurable rightId) :
    Measurable (fun input => EndpointOperation.split (state input) (parent input)
      (height input) (endpoint input) (theta input) (hheight input) (hendpoint input)
      (hlower input) (hupper input) (x input) (y input) (swapped input) (leftId input) (rightId input)) := by
  have hlabels : Measurable (fun input => EndpointOperation.labels (leftId input) (rightId input)) := by
    apply measurable_pi_lambda
    intro side
    cases side
    · exact (Measurable.of_discrete : Measurable PieceId.endpoint).comp hl
    · exact (Measurable.of_discrete : Measurable PieceId.endpoint).comp hr
  have hrectangles : Measurable (fun input side =>
      (EndpointOperation.localRectangle (height input) (endpoint input) (theta input)
        (hheight input) (hendpoint input) (hlower input) (hupper input) side).map
        (x input) (y input) (swapped input)) := by
    apply measurable_pi_lambda
    intro side
    apply measurable_rectangle_map x y swapped _ hx hy hswap
    cases side
    · exact measurable_rectangle_mk _ _ _ _ _ _ measurable_const measurable_const (ht.mul he) hh
    · exact measurable_rectangle_mk _ _ _ _ _ _ (ht.mul he) measurable_const
        ((measurable_const.sub ht).mul he) hh
  exact measurable_refineFamily state parent _ _ hs hp hlabels hrectangles

theorem measurable_freshEndpointAvoiding {Input : Type*} [MeasurableSpace Input]
    (state : Input → PackingState.State) (forbidden : Input → Finset PieceId)
    (hs : Measurable state) (hf : Measurable forbidden) :
    Measurable (fun input => (state input).freshEndpointAvoiding (forbidden input)) :=
  (Measurable.of_discrete : Measurable (fun pair : Finset PieceId × Finset PieceId =>
    freshEndpointId (pair.1 ∪ pair.2))).comp ((measurable_state_active.comp hs).prodMk hf)

theorem measurable_row_terminalOrigin {Input : Type*} [MeasurableSpace Input]
    (row : Input → RowOperation.PrescribedRow) (x y : Input → ℝ) (swapped : Input → Bool)
    (hr : Measurable row) (hx : Measurable x) (hy : Measurable y) (hswap : Measurable swapped) :
    Measurable (fun input => RowOperation.terminalOrigin (row input) (x input) (y input) (swapped input)) := by
  have hoffset : Measurable (fun input =>
      RowPacking.rowOffset (fun index => tileWidth ((row input).indices index) false) (row input).demand) := by
    have heq : (fun input => RowPacking.rowOffset (fun index => tileWidth ((row input).indices index) false)
        (row input).demand) = (fun input => (row input).W - (row input).endpoint) := by
      funext input
      unfold RowOperation.PrescribedRow.endpoint
      ring
    rw [heq]
    exact (measurable_row_width.comp hr).sub (measurable_row_endpoint.comp hr)
  simpa only [RowOperation.terminalOrigin, horizontalShift, AffineBoxes.mapPoint, add_zero] using
    (Measurable.ite (hswap (measurableSet_singleton true))
      (hx.prodMk (hy.add hoffset)) ((hx.add hoffset).prodMk hy))

theorem measurable_splitPlacedTerminal {Input : Type*} [MeasurableSpace Input]
    (state : Input → PackingState.State) (forbidden : Input → Finset PieceId) (terminalId : Input → ℕ)
    (row : Input → RowOperation.PrescribedRow) (x y : Input → ℝ) (swapped : Input → Bool)
    (theta : Input → ℝ) (hlower : ∀ input, 0 ≤ theta input) (hupper : ∀ input, theta input ≤ 1)
    (hs : Measurable state) (hf : Measurable forbidden) (hid : Measurable terminalId)
    (hr : Measurable row) (hx : Measurable x) (hy : Measurable y)
    (hswap : Measurable swapped) (ht : Measurable theta) :
    Measurable (fun input => splitPlacedTerminal (state input) (forbidden input) (terminalId input)
      (row input) (x input) (y input) (swapped input) (theta input) (hlower input) (hupper input)) := by
  have hparent := (Measurable.of_discrete : Measurable PieceId.endpoint).comp hid
  have hforbidden : Measurable (fun input => insert (PieceId.endpoint (terminalId input)) (forbidden input)) :=
    (Measurable.of_discrete : Measurable (fun pair : PieceId × Finset PieceId => insert pair.1 pair.2)).comp
      (hparent.prodMk hf)
  have hnew := measurable_freshEndpointAvoiding state _ hs hforbidden
  have horigin := measurable_row_terminalOrigin row x y swapped hr hx hy hswap
  exact measurable_endpoint_split state _ _ _ theta (fun input => (row input).height_pos.le)
    (fun input => (row input).endpoint_positive.le) hlower hupper _ _ swapped _ _ hs hparent
    (measurable_row_height.comp hr) (measurable_row_endpoint.comp hr) ht horigin.fst horigin.snd hswap
    hnew (hnew.add measurable_const)

theorem measurable_row_startAndSplit {Input : Type*} [MeasurableSpace Input]
    (state : Input → PackingState.State) (forbidden : Input → Finset PieceId) (parent : Input → PieceId)
    (row : Input → RowOperation.PrescribedRow) (x y : Input → ℝ) (swapped : Input → Bool)
    (theta : Input → ℝ) (hlower : ∀ input, 0 ≤ theta input) (hupper : ∀ input, theta input ≤ 1)
    (hs : Measurable state) (hf : Measurable forbidden) (hp : Measurable parent)
    (hr : Measurable row) (hx : Measurable x) (hy : Measurable y)
    (hswap : Measurable swapped) (ht : Measurable theta) :
    Measurable (fun input => RowOperation.startAndSplit (state input) (forbidden input) (parent input)
      (row input) (x input) (y input) (swapped input) (theta input) (hlower input) (hupper input)) := by
  have hid := measurable_freshEndpointAvoiding state forbidden hs hf
  have hstart := measurable_row_start state parent row x y swapped _ hs hp hr hx hy hswap hid
  exact measurable_splitPlacedTerminal _ forbidden _ row x y swapped theta hlower hupper
    hstart hf hid hr hx hy hswap ht

theorem measurable_main_startAndSplit {Input : Type*} [MeasurableSpace Input]
    (state : Input → PackingState.State) (forbidden : Input → Finset PieceId)
    (row : Input → RowOperation.PrescribedRow) (longSide : Input → ℝ)
    (hfit : ∀ input, (row input).H ≤ longSide input)
    (x y : Input → ℝ) (swapped : Input → Bool)
    (theta : Input → ℝ) (hlower : ∀ input, 0 ≤ theta input) (hupper : ∀ input, theta input ≤ 1)
    (hs : Measurable state) (hf : Measurable forbidden) (hr : Measurable row) (hlong : Measurable longSide)
    (hx : Measurable x) (hy : Measurable y) (hswap : Measurable swapped) (ht : Measurable theta) :
    Measurable (fun input => MainRowOperation.startAndSplit (state input) (forbidden input)
      (row input) (longSide input) (hfit input) (x input) (y input) (swapped input)
      (theta input) (hlower input) (hupper input)) := by
  have hid := measurable_freshEndpointAvoiding state forbidden hs hf
  have hstart := measurable_main_start state row longSide hfit x y swapped _ hs hr hlong hx hy hswap hid
  exact measurable_splitPlacedTerminal _ forbidden _ row x y swapped theta hlower hupper
    hstart hf hid hr hx hy hswap ht

theorem measurable_physical_rectangle {Input : Type*} [MeasurableSpace Input]
    (state : Input → Physical.State) (key : Input → PieceId) (hs : Measurable state) (hk : Measurable key) :
    Measurable (fun input => (state input).geometry.rectangles (key input)) :=
  measurable_dynamic_evaluation key _ hk
    (measurable_state_rectangles.comp (measurable_physical_geometry.comp hs))

theorem measurable_inheritedGeometry {Input : Type*} [MeasurableSpace Input]
    (state : Input → Physical.State) (parent : Input → PieceId) (row : Input → RowOperation.PrescribedRow)
    (theta : Input → ℝ) (hlower : ∀ input, 0 ≤ theta input) (hupper : ∀ input, theta input ≤ 1)
    (hs : Measurable state) (hp : Measurable parent) (hr : Measurable row) (ht : Measurable theta) :
    Measurable (fun input => (state input).inheritedGeometry (parent input) (row input)
      (theta input) (hlower input) (hupper input)) := by
  have hrectangle := measurable_physical_rectangle state parent hs hp
  exact measurable_row_startAndSplit _ _ parent row _ _ _ theta hlower hupper
    (measurable_physical_geometry.comp hs)
    (measurable_registry_registered.comp (measurable_physical_registry.comp hs)) hp hr
    (measurable_rectangle_x.comp hrectangle) (measurable_rectangle_y.comp hrectangle)
    (measurable_rectangle_longOrientation.comp hrectangle) ht

theorem measurable_commitInherited {Input : Type*} [MeasurableSpace Input]
    (state : Input → Physical.State) (parent : Input → PieceId) (row : Input → RowOperation.PrescribedRow)
    (theta : Input → ℝ) (hlower : ∀ input, 0 ≤ theta input) (hupper : ∀ input, theta input ≤ 1)
    (hs : Measurable state) (hp : Measurable parent) (hr : Measurable row) (ht : Measurable theta) :
    Measurable (fun input => (state input).commitInherited (parent input) (row input)
      (theta input) (hlower input) (hupper input)) := by
  have hg := measurable_inheritedGeometry state parent row theta hlower hupper hs hp hr ht
  have hregistry := measurable_registry_activate.comp ((measurable_physical_registry.comp hs).prodMk hp)
  have hrnew := measurable_registry_registerGeometry.comp
    (hregistry.prodMk (hg.prodMk (measurable_physical_cursor.comp hs)))
  exact measurable_physical_mk _ _ _ _ _ _ hg hrnew (measurable_physical_labels.comp hs)
    (measurable_physical_mainReserved.comp hs) (measurable_physical_cursor.comp hs)
    (measurable_physical_nextMain.comp hs)

theorem measurable_mainGeometry {Input : Type*} [MeasurableSpace Input]
    (state : Input → Physical.State) (row : Input → RowOperation.PrescribedRow)
    (hfit : ∀ input, (row input).H ≤ ((state input).geometry.rectangles .primary).longSide)
    (theta : Input → ℝ) (hlower : ∀ input, 0 ≤ theta input) (hupper : ∀ input, theta input ≤ 1)
    (hs : Measurable state) (hr : Measurable row) (ht : Measurable theta) :
    Measurable (fun input => (state input).mainGeometry (row input) (hfit input)
      (theta input) (hlower input) (hupper input)) := by
  have hrectangle := measurable_physical_rectangle state (fun _ => .primary) hs measurable_const
  exact measurable_main_startAndSplit _ _ row _ hfit _ _ _ theta hlower hupper
    (measurable_physical_geometry.comp hs)
    (measurable_registry_registered.comp (measurable_physical_registry.comp hs)) hr
    (measurable_rectangle_longSide.comp hrectangle)
    (measurable_rectangle_x.comp hrectangle) (measurable_rectangle_y.comp hrectangle)
    (measurable_rectangle_shortOrientation.comp hrectangle) ht

theorem measurable_commitMain {Input : Type*} [MeasurableSpace Input]
    (state : Input → Physical.State) (row : Input → RowOperation.PrescribedRow)
    (hfit : ∀ input, (row input).H ≤ ((state input).geometry.rectangles .primary).longSide)
    (theta : Input → ℝ) (hlower : ∀ input, 0 ≤ theta input) (hupper : ∀ input, theta input ≤ 1)
    (nextMain : Input → ℕ) (hs : Measurable state) (hr : Measurable row)
    (ht : Measurable theta) (hn : Measurable nextMain) :
    Measurable (fun input => (state input).commitMain (row input) (hfit input)
      (theta input) (hlower input) (hupper input) (nextMain input)) := by
  have hg := measurable_mainGeometry state row hfit theta hlower hupper hs hr ht
  have hrnew := measurable_registry_registerGeometry.comp
    ((measurable_physical_registry.comp hs).prodMk (hg.prodMk (measurable_physical_cursor.comp hs)))
  have hm : Measurable (fun input => (state input).mainReserved ∪ rowMembers (row input)) :=
    (Measurable.of_discrete : Measurable (fun pair : Finset ℕ × Finset ℕ => pair.1 ∪ pair.2)).comp
      ((measurable_physical_mainReserved.comp hs).prodMk (measurable_rowMembers.comp hr))
  exact measurable_physical_mk _ _ _ _ _ _ hg hrnew (measurable_physical_labels.comp hs)
    hm (measurable_physical_cursor.comp hs) hn

theorem measurable_registry_assign {Input : Type*} [MeasurableSpace Input]
    (registry : Input → Registry) (key : Input → PieceId) (indices : Input → Finset ℕ)
    (hr : Measurable registry) (hk : Measurable key) (hi : Measurable indices) :
    Measurable (fun input => (registry input).assign (key input) (indices input)) := by
  have hrecords := measurable_registry_records.comp hr
  have hjob := measurable_dynamic_evaluation key _ hk hrecords
  have hreplacement := measurable_job_assign.comp (hjob.prodMk hi)
  exact measurable_registry_mk _ _ (measurable_registry_registered.comp hr)
    (measurable_dynamic_update key _ _ hk hrecords hreplacement)

theorem measurable_commitAssignment {Input : Type*} [MeasurableSpace Input]
    (state : Input → Physical.State) (key : Input → PieceId) (indices : Input → Finset ℕ)
    (hs : Measurable state) (hk : Measurable key) (hi : Measurable indices) :
    Measurable (fun input => (state input).commitAssignment (key input) (indices input)) :=
  measurable_physical_mk _ _ _ _ _ _ (measurable_physical_geometry.comp hs)
    (measurable_registry_assign _ key indices (measurable_physical_registry.comp hs) hk hi)
    (measurable_physical_labels.comp hs) (measurable_physical_mainReserved.comp hs)
    (measurable_physical_cursor.comp hs) (measurable_physical_nextMain.comp hs)

theorem measurable_commitLabels {Input : Type*} [MeasurableSpace Input]
    (state : Input → Physical.State) (labels : Input → ℕ → IndexLabel)
    (hs : Measurable state) (hl : Measurable labels) :
    Measurable (fun input => (state input).commitLabels (labels input)) :=
  measurable_physical_mk _ _ _ _ _ _ (measurable_physical_geometry.comp hs)
    (measurable_physical_registry.comp hs) hl (measurable_physical_mainReserved.comp hs)
    (measurable_physical_cursor.comp hs) (measurable_physical_nextMain.comp hs)

end

end TailPacking.PhysicalMeasurability
