import ProofFormalization.AllocationMeasurability
import ProofFormalization.AllocatedRows

/-! A total measurable constructor of the actual proof-carrying PrescribedRow.
The checks are numerical finite-row conditions; invalid data returns none. -/

namespace TailPacking.CheckedRows

open Set MeasureTheory PackingState Scheduling ProtocolMeasurability

noncomputable section

abbrev RawData := ℝ × ℝ × Finset ℕ

def Good (raw : RawData) : Prop :=
  0 < raw.2.1 ∧ (∑ index ∈ raw.2.2, tileWidth index false) < raw.1 ∧
    ∀ index ∈ raw.2.2, tileHeight index false ≤ raw.2.1

def makeRow (raw : RawData) (hgood : Good raw) : RowOperation.PrescribedRow :=
  { W := raw.1
    H := raw.2.1
    demand := raw.2.2.card
    indices := MainRows.orderedIndices raw.2.2
    height_pos := hgood.1
    indices_distinct := MainRows.orderedIndices_injective raw.2.2
    tile_height_upper := fun _ hindex => hgood.2.2 _ (MainRows.orderedIndices_mem _ hindex)
    width_fits := by
      unfold RowPacking.rowOffset
      dsimp only
      rw [MainRows.sum_orderedIndices raw.2.2 (fun index => tileWidth index false)]
      exact hgood.2.1 }

def checkRow (width height : ℝ) (members : Finset ℕ) : Option RowOperation.PrescribedRow := by
  classical
  exact if hgood : Good (width, height, members) then some (makeRow _ hgood) else none

def rowCoordinates (row : RowOperation.PrescribedRow) : ℝ × ℝ × ℕ × (ℕ → ℕ) :=
  (row.W, row.H, row.demand, row.indices)

instance prescribedRow_measurableSpace : MeasurableSpace RowOperation.PrescribedRow :=
  MeasurableSpace.comap rowCoordinates inferInstance

instance optionalRow_measurableSpace : MeasurableSpace (Option RowOperation.PrescribedRow) :=
  MeasurableSpace.comap (Equiv.optionEquivSumPUnit.{0, 0} RowOperation.PrescribedRow)
    (inferInstance : MeasurableSpace (RowOperation.PrescribedRow ⊕ PUnit))

theorem rowCoordinates_injective : Function.Injective rowCoordinates := by
  intro left right heq
  cases left
  cases right
  simp only [rowCoordinates, Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  rfl

@[fun_prop] theorem measurable_rowCoordinates : Measurable rowCoordinates := comap_measurable _
@[fun_prop] theorem measurable_row_width : Measurable RowOperation.PrescribedRow.W := measurable_rowCoordinates.fst
@[fun_prop] theorem measurable_row_height : Measurable RowOperation.PrescribedRow.H := measurable_rowCoordinates.snd.fst
@[fun_prop] theorem measurable_row_demand : Measurable RowOperation.PrescribedRow.demand := measurable_rowCoordinates.snd.snd.fst
@[fun_prop] theorem measurable_row_indices : Measurable RowOperation.PrescribedRow.indices := measurable_rowCoordinates.snd.snd.snd

@[fun_prop] theorem measurable_optionalRow_some : Measurable (some : RowOperation.PrescribedRow → Option RowOperation.PrescribedRow) := by
  apply measurable_comap_iff.mpr
  exact measurable_inl

theorem measurableSet_good : MeasurableSet {raw : RawData | Good raw} := by
  have hheight : MeasurableSet {raw : RawData | 0 < raw.2.1} :=
    measurableSet_lt measurable_const measurable_snd.fst
  have hwidth : MeasurableSet {raw : RawData | (∑ index ∈ raw.2.2, tileWidth index false) < raw.1} :=
    measurableSet_lt ((Measurable.of_discrete : Measurable (fun members : Finset ℕ =>
      ∑ index ∈ members, tileWidth index false)).comp measurable_snd.snd) measurable_fst
  have hfit : MeasurableSet {raw : RawData | ∀ index ∈ raw.2.2, tileHeight index false ≤ raw.2.1} := by
    rw [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro index
    have hmem : MeasurableSet {raw : RawData | index ∈ raw.2.2} :=
      measurable_snd.snd ((Set.to_countable {members : Finset ℕ | index ∈ members}).measurableSet)
    have hle : MeasurableSet {raw : RawData | tileHeight index false ≤ raw.2.1} :=
      measurableSet_le measurable_const measurable_snd.fst
    have heq : {raw : RawData | index ∈ raw.2.2 → tileHeight index false ≤ raw.2.1} =
        {raw : RawData | index ∈ raw.2.2}ᶜ ∪ {raw : RawData | tileHeight index false ≤ raw.2.1} := by
      ext raw
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff]
      tauto
    rw [heq]
    exact hmem.compl.union hle
  exact hheight.inter (hwidth.inter hfit)

@[fun_prop] theorem measurable_makeRow :
    Measurable (fun raw : {raw : RawData // Good raw} => makeRow raw.val raw.property) := by
  apply measurable_comap_iff.mpr
  have hmembers : Measurable (fun raw : {raw : RawData // Good raw} => raw.val.2.2) :=
    measurable_subtype_coe.snd.snd
  exact measurable_subtype_coe.fst.prodMk
    (measurable_subtype_coe.snd.fst.prodMk
      (((Measurable.of_discrete : Measurable (Finset.card : Finset ℕ → ℕ)).comp hmembers).prodMk
        ((Measurable.of_discrete : Measurable MainRows.orderedIndices).comp hmembers)))

@[fun_prop] theorem measurable_checkRow : Measurable (fun raw : RawData =>
    checkRow raw.1 raw.2.1 raw.2.2) := by
  classical
  exact (measurable_optionalRow_some.comp measurable_makeRow).dite measurable_const measurableSet_good

theorem checkRow_of_good (width height : ℝ) (members : Finset ℕ)
    (hgood : Good (width, height, members)) :
    checkRow width height members = some (makeRow (width, height, members) hgood) := by
  simp only [checkRow, dif_pos hgood]

theorem checkRow_of_not_good (width height : ℝ) (members : Finset ℕ)
    (hbad : ¬ Good (width, height, members)) : checkRow width height members = none := by
  simp only [checkRow, dif_neg hbad]

theorem checkRow_eq_none_iff (width height : ℝ) (members : Finset ℕ) :
    checkRow width height members = none ↔ ¬ Good (width, height, members) := by
  classical
  by_cases hgood : Good (width, height, members) <;> simp [checkRow, hgood]

theorem makeRow_data (raw : RawData) (hgood : Good raw) :
    (makeRow raw hgood).W = raw.1 ∧ (makeRow raw hgood).H = raw.2.1 ∧
      (makeRow raw hgood).demand = raw.2.2.card ∧
      (makeRow raw hgood).indices = MainRows.orderedIndices raw.2.2 := ⟨rfl, rfl, rfl, rfl⟩

theorem makeRow_members (raw : RawData) (hgood : Good raw) :
    rowMembers (makeRow raw hgood) = raw.2.2 := by
  ext index
  rw [mem_rowMembers]
  constructor
  · rintro ⟨position, hposition⟩
    exact hposition ▸ MainRows.orderedIndices_mem raw.2.2 position.isLt
  · intro hindex
    obtain ⟨position, hposition, heq⟩ := MainRows.orderedIndices_surjective raw.2.2 hindex
    exact ⟨⟨position, hposition⟩, heq⟩

theorem checkRow_some_data (width height : ℝ) (members : Finset ℕ)
    (row : RowOperation.PrescribedRow) (hrow : checkRow width height members = some row) :
    Good (width, height, members) ∧ row.W = width ∧ row.H = height ∧
      row.demand = members.card ∧ row.indices = MainRows.orderedIndices members ∧ rowMembers row = members := by
  classical
  by_cases hgood : Good (width, height, members)
  · rw [checkRow_of_good _ _ _ hgood] at hrow
    cases Option.some.inj hrow
    exact ⟨hgood, rfl, rfl, rfl, rfl, makeRow_members _ hgood⟩
  · rw [checkRow_of_not_good _ _ _ hgood] at hrow
    contradiction

theorem checkRow_eq_some_iff (width height : ℝ) (members : Finset ℕ)
    (row : RowOperation.PrescribedRow) :
    checkRow width height members = some row ↔
      ∃ hgood : Good (width, height, members), row = makeRow (width, height, members) hgood := by
  constructor
  · intro hrow
    have hgood := (checkRow_some_data width height members row hrow).1
    refine ⟨hgood, ?_⟩
    rw [checkRow_of_good _ _ _ hgood] at hrow
    exact (Option.some.inj hrow).symm
  · rintro ⟨hgood, rfl⟩
    exact checkRow_of_good _ _ _ hgood

theorem makeRow_endpoint (raw : RawData) (hgood : Good raw) :
    (makeRow raw hgood).endpoint = raw.1 - ∑ index ∈ raw.2.2, tileWidth index false := by
  unfold RowOperation.PrescribedRow.endpoint makeRow RowPacking.rowOffset
  dsimp only
  rw [MainRows.sum_orderedIndices raw.2.2 (fun index => tileWidth index false)]

theorem good_empty_iff (width height : ℝ) :
    Good (width, height, ∅) ↔ 0 < height ∧ 0 < width := by
  simp [Good]

theorem makeRow_proof_irrelevant (raw : RawData) (first second : Good raw) :
    makeRow raw first = makeRow raw second := rfl

@[fun_prop] theorem measurable_rowMembers : Measurable rowMembers := by
  have hfixed : ∀ members : Finset ℕ, Measurable (fun indices : ℕ → ℕ => members.image indices) := by
    intro members
    induction members using Finset.induction_on with
    | empty => simpa only [Finset.image_empty] using (measurable_const :
        Measurable (fun _ : ℕ → ℕ => (∅ : Finset ℕ)))
    | @insert index members hnotmem ih =>
        simp only [Finset.image_insert]
        exact (Measurable.of_discrete : Measurable (fun pair : ℕ × Finset ℕ => insert pair.1 pair.2)).comp
          ((measurable_pi_apply index).prodMk ih)
  have h : Measurable (fun input : ℕ × (ℕ → ℕ) => (Finset.range input.1).image input.2) :=
    measurable_from_prod_countable_right (fun count => hfixed (Finset.range count))
  exact h.comp (measurable_row_demand.prodMk measurable_row_indices)

@[fun_prop] theorem measurable_row_endpoint : Measurable RowOperation.PrescribedRow.endpoint := by
  have hindices : Measurable (fun row : RowOperation.PrescribedRow => Finset.range row.demand) :=
    (Measurable.of_discrete : Measurable Finset.range).comp measurable_row_demand
  have hwidth : ∀ index, Measurable (fun row : RowOperation.PrescribedRow => tileWidth (row.indices index) false) :=
    fun index => (Measurable.of_discrete : Measurable (fun index : ℕ => tileWidth index false)).comp
      ((measurable_pi_apply index).comp measurable_row_indices)
  exact measurable_row_width.sub (measurable_dynamic_finset_sum _ _ hindices hwidth)

/-- Any valid prescribed row using the canonical ordered enumeration is exactly
the result of the total checker on its numerical data. -/
theorem checkRow_of_prescribedRow (row : RowOperation.PrescribedRow) (members : Finset ℕ)
    (hdemand : row.demand = members.card) (hindices : row.indices = MainRows.orderedIndices members) :
    checkRow row.W row.H members = some row := by
  have hgood : Good (row.W, row.H, members) := by
    refine ⟨row.height_pos, ?_, ?_⟩
    · have hfit := row.width_fits
      unfold RowPacking.rowOffset at hfit
      rw [hdemand, hindices, MainRows.sum_orderedIndices members (fun index => tileWidth index false)] at hfit
      exact hfit
    · intro index hindex
      obtain ⟨position, hposition, heq⟩ := MainRows.orderedIndices_surjective members hindex
      have hheight := row.tile_height_upper position (by omega)
      rw [hindices, heq] at hheight
      exact hheight
  rw [checkRow_of_good _ _ _ hgood]
  congr 1
  apply rowCoordinates_injective
  simp only [rowCoordinates, makeRow, hdemand, hindices]

/-- The previously proved inherited-row construction is recovered exactly;
its capacity and scale arguments certify the same checked numerical builder. -/
theorem checkRow_allocatedRow {job : JobRecord} (hvalid : job.Valid) {members : Finset ℕ}
    (hassigned : job.assignment = some members) (hscale : InheritedRows.InheritedScale job.height)
    (hnatural : job.width ≤ 16 * job.height ^ (4 / 5 : ℝ)) :
    checkRow job.width job.height members =
      some (JobRecord.allocatedRow hvalid hassigned hscale hnatural) := by
  have hdata := JobRecord.allocatedRow_dimensions hvalid hassigned hscale hnatural
  have h := checkRow_of_prescribedRow (JobRecord.allocatedRow hvalid hassigned hscale hnatural)
    members hdata.2.2 rfl
  simpa only [hdata.1, hdata.2.1] using h

/-- Eliminate an optional checked row while retaining measurable auxiliary
state. This is the interface for a program's success/failure transition. -/
theorem measurable_optionalRow_cases {Input Output : Type*} [MeasurableSpace Input]
    [MeasurableSpace Output] (onNone : Input → Output)
    (onSome : RowOperation.PrescribedRow × Input → Output)
    (hnone : Measurable onNone) (hsome : Measurable onSome) :
    Measurable (fun input : Option RowOperation.PrescribedRow × Input =>
      match input.1 with
      | none => onNone input.2
      | some row => onSome (row, input.2)) := by
  have hencode : Measurable (Equiv.optionEquivSumPUnit.{0, 0} RowOperation.PrescribedRow) :=
    comap_measurable _
  have h := (hsome.sumElim (hnone.comp measurable_snd)).comp
    ((MeasurableEquiv.sumProdDistrib RowOperation.PrescribedRow PUnit Input).measurable.comp
      (hencode.prodMap measurable_id))
  convert h using 1
  funext input
  rcases input with ⟨optional, auxiliary⟩
  cases optional <;> rfl

end
end TailPacking.CheckedRows
