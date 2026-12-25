import ProofFormalization.RuntimePrincipalExecution
import ProofFormalization.RuntimeRegistrationTime
import ProofFormalization.RuntimeMetadata
import ProofFormalization.SourcePoolBounds

/-! Actual inherited rows identify immutable source records at the physical freeze.
Only positive output requires full-window containment; zero-output boundary jobs
are intentionally not asserted to have their full windows in the narrow envelope. -/
namespace TailPacking.PrincipalLedger

open Set PackingState Scheduling
noncomputable section
set_option maxHeartbeats 800000

/-- Readiness identifies the actual parent record, dimensions, assignment and eligibility. -/
theorem ready_inherited_record {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (core : runtime.physical.Core m) {row : RowOperation.PrescribedRow}
    (ready : RuntimeGeometry.RowReady m a runtime row) (key : PieceId)
    (hparent : runtime.parent = some key) :
    key.IsJob ∧ key ∈ runtime.physical.registry.registered ∧
      row.W = (runtime.physical.registry.records key).width ∧
      row.H = (runtime.physical.registry.records key).height ∧
      (runtime.physical.registry.records key).assignment = some (rowMembers row) ∧
      ∀ i ∈ rowMembers row, i ∈ Windows.admissible row.H := by
  cases ready with
  | inherited other hother hjob hactive indices hassigned hchecked =>
      have heq : other = key := Option.some.inj (hother.symm.trans hparent)
      subst other
      have hregistered := ((core.waiting key hjob).1.mp hactive).1
      have hshape := (core.waiting key hjob).2 hactive
      have hd := CheckedRows.checkRow_some_data _ _ _ row hchecked
      have ha : (runtime.physical.registry.records key).assignment = some (rowMembers row) := by
        rw [hd.2.2.2.2.2]
        exact hassigned
      refine ⟨hjob, hregistered, hd.2.1.trans hshape.1.symm,
        hd.2.2.1.trans hshape.2.symm, ha, ?_⟩
      have hv := (core.valid_records key hregistered).2.2.2.2
      rw [ha] at hv
      intro i hi
      rw [hd.2.2.1, ← hshape.2]
      exact hv.2 hi
  | main hnone => simp [hnone] at hparent

/-- The inherited-row member set is the literal allocation computed from actual labels. -/
theorem ready_inherited_canonical {m : ℕ} (hm : 1 ≤ m) {a : ℝ}
    (horizon time : ℕ) (sample : AdaptiveQueries.Sample)
    (core : (ConstructionRuntime.run m horizon time sample).physical.Core m)
    {row : RowOperation.PrescribedRow}
    (ready : RuntimeGeometry.RowReady m a (ConstructionRuntime.run m horizon time sample) row)
    (key : PieceId) (hparent : (ConstructionRuntime.run m horizon time sample).parent = some key) :
    rowMembers row = ActualJobAllocation.assignment
      (ConstructionRuntime.run m horizon time sample).physical.labels m
      ((ConstructionRuntime.run m horizon time sample).physical.registry.records key) key := by
  have hr := ready_inherited_record core ready key hparent
  exact (ConstructionRuntime.run_records hm horizon time sample).canonical key hr.2.1 _ hr.2.2.2.2.1

/-- A positive row contribution has a genuinely positive contributing source position. -/
theorem positive_row_load_source (row : RowOperation.PrescribedRow) (parent : Option PieceId) (N : ℕ)
    (hload : 0 < (rowEntry row parent).load N) :
    ∃ i ∈ rowMembers row,
      0 < Jobs.fractionalLoad N (1 / (i : ℝ)) (row.H - 1 / ((i : ℝ) + 1)) := by
  by_contra hn
  push_neg at hn
  have hle : (rowEntry row parent).load N ≤ 0 := by
    exact Finset.sum_nonpos hn
  linarith

/-- Any actual inherited row with positive output has its entire parent window
in the narrow source envelope, with the exact limiting upper endpoint retained. -/
theorem ready_positive_inherited_window {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (core : runtime.physical.Core m) {row : RowOperation.PrescribedRow}
    (ready : RuntimeGeometry.RowReady m a runtime row) (key : PieceId)
    (hparent : runtime.parent = some key) (N : ℕ)
    (hsmall : row.H ≤ 1 / (40 : ℝ) ^ 4)
    (hload : 0 < (rowEntry row (some key)).load N) :
    ∀ j ∈ Windows.admissible (runtime.physical.registry.records key).height,
      (N : ℝ) ^ (4 / 5 : ℝ) - 4 * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) ≤ (j : ℝ) ∧
      (j : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
        4 * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) := by
  have hr := ready_inherited_record core ready key hparent
  obtain ⟨i, hi, hpositive⟩ := positive_row_load_source row (some key) N hload
  rw [← hr.2.2.2.1]
  exact Sources.positive_output_full_window_envelope N i row.H hsmall (hr.2.2.2.2.2 i hi) hpositive

/-- Early creation and actual positive output give the strict pre-freeze birth bound. -/
theorem ready_positive_inherited_created {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (core : runtime.physical.Core m) (hearly : runtime.physical.registry.CreationEarly)
    {row : RowOperation.PrescribedRow} (ready : RuntimeGeometry.RowReady m a runtime row)
    (key : PieceId) (hparent : runtime.parent = some key) (N : ℕ)
    (hload : 0 < (rowEntry row (some key)).load N) :
    ((runtime.physical.registry.records key).created : ℝ) ≤
      (825 / 1000 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) := by
  have hr := ready_inherited_record core ready key hparent
  obtain ⟨i, hi, hpositive⟩ := positive_row_load_source row (some key) N hload
  have heligible := hr.2.2.2.2.2 i hi
  have hN := Sources.positive_fractionalLoad_eligible N _ _ hpositive
  have hprofile := (Windows.admissible_iff_profile row.H i).mp heligible
  have hup := CausalBounds.principal_source_upper heligible.1 hN hprofile.2
  have hpow : (11 / 10 : ℝ) ^ (4 / 5 : ℝ) ≤ 11 / 10 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 11 / 10)
      (by norm_num : (4 / 5 : ℝ) ≤ 1)
  have hu := hup.trans (mul_le_mul_of_nonneg_right hpow
    (Real.rpow_nonneg (Nat.cast_nonneg N) _))
  have hc := hearly key hr.2.1 i (hr.2.2.2.1 ▸ heligible)
  nlinarith

/-- Positive source rows executed after the physical freeze were already registered
there. Dimensions are recovered from real timestamp persistence, not an independence assumption. -/
theorem ready_positive_inherited_frozen {m : ℕ} {a : ℝ} (horizon first last : ℕ)
    (sample : AdaptiveQueries.Sample) (horder : first ≤ last) (N : ℕ)
    (hS : 100 ≤ (N : ℝ) ^ (4 / 5 : ℝ))
    (hfreeze : (ConstructionRuntime.run m horizon first sample).physical.cursor =
      ⌊(85 / 100 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ)⌋₊)
    (core : (ConstructionRuntime.run m horizon last sample).physical.Core m)
    (hearly : (ConstructionRuntime.run m horizon last sample).physical.registry.CreationEarly)
    {row : RowOperation.PrescribedRow}
    (ready : RuntimeGeometry.RowReady m a (ConstructionRuntime.run m horizon last sample) row)
    (key : PieceId) (hparent : (ConstructionRuntime.run m horizon last sample).parent = some key)
    (hload : 0 < (rowEntry row (some key)).load N) :
    key ∈ (ConstructionRuntime.run m horizon first sample).physical.registry.registered ∧
      row.W = ((ConstructionRuntime.run m horizon first sample).physical.registry.records key).width ∧
      row.H = ((ConstructionRuntime.run m horizon first sample).physical.registry.records key).height := by
  have hr := ready_inherited_record core ready key hparent
  have hc := ready_positive_inherited_created core hearly ready key hparent N hload
  have hcreated : ((ConstructionRuntime.run m horizon last sample).physical.registry.records key).created <
      (ConstructionRuntime.run m horizon first sample).physical.cursor := by
    rw [hfreeze]
    have hf : (((ConstructionRuntime.run m horizon last sample).physical.registry.records key).created + 1 : ℝ) ≤
        (85 / 100 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) := by linarith
    have hnat := Nat.le_floor (show
      ((((ConstructionRuntime.run m horizon last sample).physical.registry.records key).created + 1 : ℕ) : ℝ) ≤
        (85 / 100 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) by exact_mod_cast hf)
    omega
  have hregistered := ConstructionRuntime.run_registered_of_created_lt_cursor m horizon sample horder key hr.2.1 hcreated
  have hpersist := (ConstructionRuntime.run_registry_persists m horizon sample horder).2 key hregistered
  exact ⟨hregistered, hr.2.2.1.trans hpersist.1, hr.2.2.2.1.trans hpersist.2.1⟩

/-- This deterministic frozen-record predicate tests possible principal output,
without inspecting a future allocation or future height mark. -/
def positiveSourcePool (registry : Registry) (N : ℕ) : Finset PieceId := by
  classical
  exact registry.registered.filter (fun key => ∃ i ∈ Windows.admissible (registry.records key).height,
    N ∈ Windows.admissible ((registry.records key).height - 1 / ((i : ℝ) + 1)))

theorem positiveSourcePool_window (registry : Registry) (N : ℕ) (key : PieceId)
    (hkey : key ∈ positiveSourcePool registry N)
    (hsmall : (registry.records key).height ≤ 1 / (40 : ℝ) ^ 4) :
    ∀ j ∈ Windows.admissible (registry.records key).height,
      (N : ℝ) ^ (4 / 5 : ℝ) - 4 * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) ≤ (j : ℝ) ∧
      (j : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
        4 * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) := by
  classical
  obtain ⟨_, i, hi, hN⟩ := Finset.mem_filter.mp hkey
  exact Sources.full_window_in_source_envelope N i _ hsmall hi hN

/-- The actual positive inherited row belongs to the pool selected from frozen
geometry alone, and its full contribution uses precisely that immutable height. -/
theorem ready_positive_inherited_frozen_pool {m : ℕ} {a : ℝ} (horizon first last : ℕ)
    (sample : AdaptiveQueries.Sample) (horder : first ≤ last) (N : ℕ)
    (hS : 100 ≤ (N : ℝ) ^ (4 / 5 : ℝ))
    (hfreeze : (ConstructionRuntime.run m horizon first sample).physical.cursor =
      ⌊(85 / 100 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ)⌋₊)
    (core : (ConstructionRuntime.run m horizon last sample).physical.Core m)
    (hearly : (ConstructionRuntime.run m horizon last sample).physical.registry.CreationEarly)
    {row : RowOperation.PrescribedRow}
    (ready : RuntimeGeometry.RowReady m a (ConstructionRuntime.run m horizon last sample) row)
    (key : PieceId) (hparent : (ConstructionRuntime.run m horizon last sample).parent = some key)
    (hload : 0 < (rowEntry row (some key)).load N) :
    key ∈ positiveSourcePool (ConstructionRuntime.run m horizon first sample).physical.registry N ∧
      (rowEntry row (some key)).load N = ∑ i ∈ rowMembers row,
        Jobs.fractionalLoad N (1 / (i : ℝ))
          (((ConstructionRuntime.run m horizon first sample).physical.registry.records key).height -
            1 / ((i : ℝ) + 1)) := by
  classical
  have hf := ready_positive_inherited_frozen horizon first last sample horder N hS hfreeze
    core hearly ready key hparent hload
  have hr := ready_inherited_record core ready key hparent
  obtain ⟨i, hi, hpositive⟩ := positive_row_load_source row (some key) N hload
  constructor
  · apply Finset.mem_filter.mpr
    refine ⟨hf.1, i, ?_, ?_⟩
    · rw [← hf.2.2]
      exact hr.2.2.2.2.2 i hi
    · rw [← hf.2.2]
      exact Sources.positive_fractionalLoad_eligible N _ _ hpositive
  · simp only [rowEntry, Entry.load, hf.2.2]

end
end TailPacking.PrincipalLedger
