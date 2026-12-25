import ProofFormalization.CheckedRows

/-! Measurability of the actual first-overflow greedy main-row selection.
The total function checks the original finite selection hypotheses and
returns zero on invalid input. It agrees with every certified selection. -/

namespace TailPacking.MainSelectionMeasurability

open Set MeasureTheory MainRows ProtocolMeasurability

noncomputable section

abbrev RawData := Finset ℕ × ℝ × ℝ

def Good (raw : RawData) : Prop :=
  0 ≤ raw.2.1 - raw.2.2 ∧
    raw.2.1 - raw.2.2 < ∑ index ∈ raw.1, (1 / (index : ℝ)) ∧
    reciprocalWidths raw.1 0 ≤ raw.2.1 - raw.2.2

def makeCount (raw : RawData) (hgood : Good raw) : ℕ :=
  (selectFiniteGreedy raw.1 raw.2.1 raw.2.2 hgood.1 hgood.2.1 hgood.2.2).count

def checkedCount (members : Finset ℕ) (width reserve : ℝ) : ℕ := by
  classical
  exact if hgood : Good (members, width, reserve) then makeCount _ hgood else 0

def selectedMembers (members : Finset ℕ) (width reserve : ℝ) : Finset ℕ :=
  (Finset.range (checkedCount members width reserve)).image (orderedIndices members)

theorem measurableSet_good : MeasurableSet {raw : RawData | Good raw} := by
  have hcapacity : Measurable (fun raw : RawData => raw.2.1 - raw.2.2) :=
    measurable_snd.fst.sub measurable_snd.snd
  exact (measurableSet_le measurable_const hcapacity).inter
    ((measurableSet_lt hcapacity ((Measurable.of_discrete : Measurable
      (fun members : Finset ℕ => ∑ index ∈ members, (1 / (index : ℝ)))).comp measurable_fst)).inter
      (measurableSet_le ((Measurable.of_discrete : Measurable
        (fun members : Finset ℕ => reciprocalWidths members 0)).comp measurable_fst) hcapacity))

@[fun_prop] theorem measurable_makeCount :
    Measurable (fun raw : {raw : RawData // Good raw} => makeCount raw.val raw.property) := by
  classical
  unfold makeCount selectFiniteGreedy greedyCount
  dsimp only
  apply Measurable.sub _ measurable_const
  apply measurable_find
  intro index
  exact measurableSet_lt
    ((measurable_snd.fst.comp measurable_subtype_coe).sub
      (measurable_snd.snd.comp measurable_subtype_coe))
    ((Measurable.of_discrete : Measurable (fun members : Finset ℕ =>
      RowPacking.rowOffset (reciprocalWidths members) index)).comp
        (measurable_fst.comp measurable_subtype_coe))

@[fun_prop] theorem measurable_checkedCount : Measurable
    (fun raw : RawData => checkedCount raw.1 raw.2.1 raw.2.2) := by
  classical
  exact Measurable.dite measurable_makeCount measurable_const measurableSet_good

@[fun_prop] theorem measurable_selectedMembers : Measurable
    (fun raw : RawData => selectedMembers raw.1 raw.2.1 raw.2.2) := by
  exact (Measurable.of_discrete : Measurable (fun pair : Finset ℕ × ℕ =>
    (Finset.range pair.2).image (orderedIndices pair.1))).comp
      (measurable_fst.prodMk measurable_checkedCount)

theorem selection_good {members : Finset ℕ} {width reserve : ℝ}
    (selection : FiniteGreedySelection members width reserve) : Good (members, width, reserve) := by
  have hnonneg : ∀ index, 0 ≤ reciprocalWidths members index :=
    fun index => div_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hsum_nonneg : 0 ≤ RowPacking.rowOffset (reciprocalWidths members) selection.count :=
    Finset.sum_nonneg (fun index _ => hnonneg index)
  refine ⟨hsum_nonneg.trans selection.fits, ?_, ?_⟩
  · have hle := RowPacking.prefix_monotone (reciprocalWidths members) hnonneg
      (show selection.count + 1 ≤ members.card by have := selection.before_end; omega)
    change RowPacking.rowOffset (reciprocalWidths members) (selection.count + 1) ≤
      ∑ index ∈ Finset.range members.card, reciprocalWidths members index at hle
    simp only [reciprocalWidths] at hle
    rw [sum_orderedIndices members (fun index => 1 / (index : ℝ))] at hle
    exact selection.next_overflows.trans_le hle
  · have hle := RowPacking.prefix_monotone (reciprocalWidths members) hnonneg
      (show 1 ≤ selection.count by have := selection.positive; omega)
    simpa only [RowPacking.prefix_succ, RowPacking.prefix_zero, zero_add] using
      hle.trans selection.fits

theorem selection_count_unique {members : Finset ℕ} {width reserve : ℝ}
    (left right : FiniteGreedySelection members width reserve) : left.count = right.count := by
  have hnonneg : ∀ index, 0 ≤ reciprocalWidths members index :=
    fun index => div_nonneg (by norm_num) (Nat.cast_nonneg _)
  apply le_antisymm
  · by_contra hnot
    have hle := RowPacking.prefix_monotone (reciprocalWidths members) hnonneg
      (show right.count + 1 ≤ left.count by omega)
    exact (not_lt_of_ge left.fits) (right.next_overflows.trans_le hle)
  · by_contra hnot
    have hle := RowPacking.prefix_monotone (reciprocalWidths members) hnonneg
      (show left.count + 1 ≤ right.count by omega)
    exact (not_lt_of_ge right.fits) (left.next_overflows.trans_le hle)

theorem checkedCount_eq_selection {members : Finset ℕ} {width reserve : ℝ}
    (selection : FiniteGreedySelection members width reserve) :
    checkedCount members width reserve = selection.count := by
  rw [checkedCount, dif_pos (selection_good selection)]
  exact selection_count_unique _ selection

theorem selectedMembers_eq_selection {members : Finset ℕ} {width reserve : ℝ}
    (selection : FiniteGreedySelection members width reserve) :
    selectedMembers members width reserve =
      (Finset.range selection.count).image (orderedIndices members) := by
  rw [selectedMembers, checkedCount_eq_selection selection]

theorem selectedMembers_eq_batch {main : Set ℕ} {m S : ℕ} {a width : ℝ}
    (batch : MainRowBatch main m S a width) :
    selectedMembers (mainCandidates main S (Bins.binStart m (batch.bin + 2)))
      width (mainReserve (S : ℝ)) = batch.members :=
  selectedMembers_eq_selection batch.selection

theorem measurable_mainCandidates {Input : Type*} [MeasurableSpace Input]
    (main : Input → Set ℕ) (first endpoint : Input → ℕ)
    (hmain : ∀ index, MeasurableSet {input | index ∈ main input})
    (hfirst : Measurable first) (hendpoint : Measurable endpoint) :
    Measurable (fun input => mainCandidates (main input) (first input) (endpoint input)) := by
  classical
  apply measurable_dynamic_finset_filter
  · exact (Measurable.of_discrete : Measurable (fun pair : ℕ × ℕ =>
      Finset.Ico pair.1 pair.2)).comp (hfirst.prodMk hendpoint)
  · exact hmain

/-- A total version of the exact choice used in `buildMainRowBatch`.
The invalid-origin branch is explicit and has no packing interpretation. -/
def containingBin (origin first : ℕ) : ℕ := by
  classical
  exact if h : 1 ≤ origin ∧ origin ≤ first then
    Classical.choose (Bins.exists_containing_bin origin h.1 first h.2) else 0

theorem containingBin_spec {origin first : ℕ} (horigin : 1 ≤ origin) (hfirst : origin ≤ first) :
    Bins.binStart origin (containingBin origin first) ≤ first ∧
      first < Bins.binStart origin (containingBin origin first + 1) := by
  rw [containingBin, dif_pos ⟨horigin, hfirst⟩]
  exact Classical.choose_spec (Bins.exists_containing_bin origin horigin first hfirst)

theorem containingBin_unique {origin first bin : ℕ} (horigin : 1 ≤ origin)
    (hstart : Bins.binStart origin bin ≤ first)
    (hend : first < Bins.binStart origin (bin + 1)) : containingBin origin first = bin := by
  have hfirst : origin ≤ first := by
    calc
      origin = Bins.binStart origin 0 := rfl
      _ ≤ Bins.binStart origin bin := (Bins.binStart_strictMono origin horigin).monotone (Nat.zero_le bin)
      _ ≤ first := hstart
  have hbin := containingBin_spec horigin hfirst
  apply le_antisymm
  · by_contra hnot
    have hle := (Bins.binStart_strictMono origin horigin).monotone
      (show bin + 1 ≤ containingBin origin first by omega)
    exact (not_lt_of_ge (hle.trans hbin.1)) hend
  · by_contra hnot
    have hle := (Bins.binStart_strictMono origin horigin).monotone
      (show containingBin origin first + 1 ≤ bin by omega)
    exact (not_lt_of_ge (hle.trans hstart)) hbin.2

def mainSelectedMembers (main : Set ℕ) (origin first : ℕ) (width : ℝ) : Finset ℕ :=
  selectedMembers (mainCandidates main first
    (Bins.binStart origin (containingBin origin first + 2))) width (mainReserve (first : ℝ))

theorem mainSelectedMembers_eq_batch {main : Set ℕ} {m S : ℕ} {a width : ℝ}
    (hm : 1 ≤ m) (batch : MainRowBatch main m S a width) :
    mainSelectedMembers main m S width = batch.members := by
  unfold mainSelectedMembers
  rw [containingBin_unique hm batch.bin_start batch.bin_end]
  exact selectedMembers_eq_batch batch

set_option maxHeartbeats 800000 in
theorem measurable_mainSelectedMembers {Input : Type*} [MeasurableSpace Input]
    (main : Input → Set ℕ) (origin first : Input → ℕ) (width : Input → ℝ)
    (hmain : ∀ index, MeasurableSet {input | index ∈ main input})
    (horigin : Measurable origin) (hfirst : Measurable first) (hwidth : Measurable width) :
    Measurable (fun input => mainSelectedMembers (main input) (origin input) (first input) (width input)) := by
  have hendpoint : Measurable (fun input =>
      Bins.binStart (origin input) (containingBin (origin input) (first input) + 2)) :=
    (Measurable.of_discrete : Measurable (fun pair : ℕ × ℕ =>
      Bins.binStart pair.1 (containingBin pair.1 pair.2 + 2))).comp (horigin.prodMk hfirst)
  have hcandidates := measurable_mainCandidates main first _ hmain hfirst hendpoint
  have hreserve : Measurable (fun input => mainReserve (first input : ℝ)) :=
    (Measurable.of_discrete : Measurable (fun index : ℕ => mainReserve (index : ℝ))).comp hfirst
  exact measurable_selectedMembers.comp (hcandidates.prodMk (hwidth.prodMk hreserve))

theorem selectedMembers_card {members : Finset ℕ} {width reserve : ℝ}
    (selection : FiniteGreedySelection members width reserve) :
    (selectedMembers members width reserve).card = selection.count := by
  rw [selectedMembers_eq_selection selection, Finset.card_image_iff.mpr]
  · exact Finset.card_range _
  · intro i hi j hj hij
    exact selection.selected_indices_distinct (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij

theorem selectedMembers_sum {members : Finset ℕ} {width reserve : ℝ}
    (selection : FiniteGreedySelection members width reserve) (f : ℕ → ℝ) :
    (∑ index ∈ selectedMembers members width reserve, f index) =
      ∑ index ∈ Finset.range selection.count, f (orderedIndices members index) := by
  rw [selectedMembers_eq_selection selection]
  exact Finset.sum_image (fun i hi j hj hij => selection.selected_indices_distinct
    (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij)

theorem selectedMembers_orderedIndices {members : Finset ℕ} {width reserve : ℝ}
    (selection : FiniteGreedySelection members width reserve) {index : ℕ}
    (hindex : index < selection.count) :
    orderedIndices (selectedMembers members width reserve) index = orderedIndices members index := by
  have hcard := selectedMembers_card selection
  have hmono : StrictMono (fun i : Fin selection.count => orderedIndices members i) :=
    fun i j hij => orderedIndices_strictMonoOn members (i.isLt.trans selection.before_end)
      (j.isLt.trans selection.before_end) hij
  have henum := Finset.orderEmbOfFin_unique hcard (f := fun i : Fin selection.count => orderedIndices members i)
    (fun i => by
      rw [selectedMembers_eq_selection selection]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr i.isLt, rfl⟩) hmono
  have hindex' : index < (selectedMembers members width reserve).card := by omega
  rw [orderedIndices, dif_pos hindex']
  have heq := congrFun henum ⟨index, hindex⟩
  calc
    (selectedMembers members width reserve).orderEmbOfFin rfl ⟨index, hindex'⟩ =
        (selectedMembers members width reserve).orderEmbOfFin hcard ⟨index, hindex⟩ :=
      Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    _ = orderedIndices members index := heq.symm

theorem selectedMembers_row_good {members : Finset ℕ} {width reserve height : ℝ}
    (selection : FiniteGreedySelection members width reserve)
    (hreserve : 0 < reserve) (hheight : 0 < height)
    (hheights : ∀ index < selection.count, tileHeight (orderedIndices members index) false ≤ height) :
    CheckedRows.Good (width, height, selectedMembers members width reserve) := by
  refine ⟨hheight, ?_, ?_⟩
  · rw [selectedMembers_sum selection (fun index => tileWidth index false)]
    have hfits := selection.fits
    change (∑ index ∈ Finset.range selection.count, tileWidth (orderedIndices members index) false) < width
    change (∑ index ∈ Finset.range selection.count, tileWidth (orderedIndices members index) false) ≤
      width - reserve at hfits
    linarith
  · intro index hindex
    rw [selectedMembers_eq_selection selection] at hindex
    obtain ⟨position, hposition, rfl⟩ := Finset.mem_image.mp hindex
    exact hheights position (Finset.mem_range.mp hposition)

theorem checked_selection_row_agrees {members : Finset ℕ} {width reserve height : ℝ}
    (selection : FiniteGreedySelection members width reserve)
    (hreserve : 0 < reserve) (hheight : 0 < height)
    (hheights : ∀ index < selection.count, tileHeight (orderedIndices members index) false ≤ height) :
    ∃ row : PackingState.RowOperation.PrescribedRow,
      CheckedRows.checkRow width height (selectedMembers members width reserve) = some row ∧
      row.W = width ∧ row.H = height ∧ row.demand = selection.count ∧
      (∀ index < row.demand, row.indices index = orderedIndices members index) ∧
      row.endpoint = (selection.toPrescribedRow hreserve height hheight hheights).endpoint := by
  let hgood := selectedMembers_row_good selection hreserve hheight hheights
  refine ⟨CheckedRows.makeRow _ hgood, CheckedRows.checkRow_of_good _ _ _ hgood, rfl, rfl,
    selectedMembers_card selection, ?_, ?_⟩
  · intro index hindex
    exact selectedMembers_orderedIndices selection (by
      change index < (selectedMembers members width reserve).card at hindex
      rwa [selectedMembers_card selection] at hindex)
  · rw [CheckedRows.makeRow_endpoint, selectedMembers_sum selection (fun index => tileWidth index false)]
    rfl

def mainCheckedRow (main : Set ℕ) (origin first : ℕ) (width mark : ℝ) :
    Option PackingState.RowOperation.PrescribedRow :=
  CheckedRows.checkRow width (markedHeight (first : ℝ) mark)
    (mainSelectedMembers main origin first width)

theorem measurable_mainCheckedRow {Input : Type*} [MeasurableSpace Input]
    (main : Input → Set ℕ) (origin first : Input → ℕ) (width mark : Input → ℝ)
    (hmain : ∀ index, MeasurableSet {input | index ∈ main input})
    (horigin : Measurable origin) (hfirst : Measurable first)
    (hwidth : Measurable width) (hmark : Measurable mark) :
    Measurable (fun input => mainCheckedRow (main input) (origin input) (first input) (width input) (mark input)) := by
  have hbase : Measurable (fun input => 1 / ((first input : ℝ) + 1)) :=
    (Measurable.of_discrete : Measurable (fun index : ℕ => 1 / ((index : ℝ) + 1))).comp hfirst
  have hpower : Measurable (fun input => (first input : ℝ) ^ (-(5 / 4 : ℝ))) :=
    (Measurable.of_discrete : Measurable (fun index : ℕ => (index : ℝ) ^ (-(5 / 4 : ℝ)))).comp hfirst
  have hheight : Measurable (fun input => markedHeight (first input : ℝ) (mark input)) :=
    hbase.add (hmark.mul hpower)
  exact CheckedRows.measurable_checkRow.comp (hwidth.prodMk (hheight.prodMk
    (measurable_mainSelectedMembers main origin first width hmain horigin hfirst hwidth)))

theorem mainCheckedRow_agrees_with_batch {main : Set ℕ} {m S : ℕ} {a width mark : ℝ}
    (hm : 1 ≤ m) (batch : MainRowBatch main m S a width)
    (hlower : 1 + heightMargin (S : ℝ) ≤ mark)
    (hupper : mark ≤ 11 / 10 - heightMargin (S : ℝ)) :
    ∃ row : PackingState.RowOperation.PrescribedRow,
      mainCheckedRow main m S width mark = some row ∧
      row.W = width ∧ row.H = markedHeight (S : ℝ) mark ∧
      row.demand = batch.selection.count ∧
      (∀ index < row.demand, row.indices index = batch.indices index) ∧
      row.endpoint = (batch.toPrescribedRow hlower hupper).endpoint := by
  have hreserve : 0 < mainReserve (S : ℝ) := mainReserve_pos
    (lt_of_lt_of_le (by norm_num) batch.scale.large)
  have hheight : 0 < markedHeight (S : ℝ) mark := (marked_height_bounds batch.height_scale hlower hupper).1
  have hheights := (batch.toPrescribedRow hlower hupper).tile_height_upper
  unfold mainCheckedRow mainSelectedMembers
  rw [containingBin_unique hm batch.bin_start batch.bin_end]
  exact checked_selection_row_agrees batch.selection hreserve hheight hheights

end

end TailPacking.MainSelectionMeasurability
