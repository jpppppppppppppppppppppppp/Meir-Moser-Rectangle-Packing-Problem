import ProofFormalization.RuntimeMainAccounting
import ProofFormalization.RuntimeLabelHistory

/-! Actual inherited-row entries retain their parent record height and
inherited labels at every future time, without conditioning on success. -/

namespace TailPacking.RuntimeInherited

open PackingState Scheduling ConstructionRuntime RuntimeGeometry PrincipalLedger RuntimeMain
open scoped BigOperators

noncomputable section

/-- Persistent record and label information for a genuinely occurred row. -/
def EntryData (m : ℕ) (runtime : ConstructionRuntime.State) (entry : Entry) (key : PieceId) : Prop :=
  key.IsJob ∧ key ∈ runtime.physical.registry.registered ∧
    (runtime.physical.registry.records key).height = entry.height ∧
    entry.members = ActualJobAllocation.assignment runtime.physical.labels m
      (runtime.physical.registry.records key) key ∧
    ∀ index ∈ entry.members,
      runtime.physical.labels index = .inherited key ∧
      ∃ bin ∈ runtime.cached, index ∈ LabelLedger.indices m bin

theorem ready_entry_data_at_future {m : ℕ} (hm : 1 ≤ m) {a : ℝ}
    (horizon : ℕ) (sample : AdaptiveQueries.Sample) {first last : ℕ} (horder : first ≤ last)
    (core : (run m horizon first sample).physical.Core m)
    {row : RowOperation.PrescribedRow} (ready : RowReady m a (run m horizon first sample) row)
    (key : PieceId) (hparent : (run m horizon first sample).parent = some key) :
    EntryData m (run m horizon last sample) (rowEntry row (some key)) key := by
  classical
  have hr := ready_inherited_record core ready key hparent
  have records := run_records hm horizon first sample
  have hcanonical := records.canonical key hr.2.1 (rowMembers row) hr.2.2.2.2.1
  have hcovered := records.covered key hr.2.1 (rowMembers row) hr.2.2.2.2.1
  have hpersist := run_registry_persists m horizon sample horder
  have hheight := (hpersist.2 key hr.2.1).2.1
  have hfutureAssignment :
      ActualJobAllocation.assignment (run m horizon last sample).physical.labels m
        ((run m horizon last sample).physical.registry.records key) key =
      ActualJobAllocation.assignment (run m horizon first sample).physical.labels m
        ((run m horizon first sample).physical.registry.records key) key := by
    unfold ActualJobAllocation.assignment
    rw [hheight]
    apply Finset.filter_congr
    intro index hindex
    rw [run_labels_eq_on_cached hm horizon sample horder (hcovered hindex)]
  refine ⟨hr.1, hpersist.1 hr.2.1, hheight.trans hr.2.2.2.1.symm,
    hcanonical.trans hfutureAssignment.symm, ?_⟩
  intro index hmember
  change index ∈ rowMembers row at hmember
  have hassigned : index ∈ ActualJobAllocation.assignment (run m horizon first sample).physical.labels m
      ((run m horizon first sample).physical.registry.records key) key := hcanonical ▸ hmember
  have hdata := Finset.mem_filter.mp hassigned
  have hcached := hcovered hdata.1
  refine ⟨(run_labels_eq_on_cached hm horizon sample horder hcached).trans hdata.2, ?_⟩
  exact LabelLedger.mem_cachedPositions.mp
    (LabelLedger.cachedPositions_mono (run_cached_mono m horizon sample horder) hcached)

/-- The invariant is only a local proof input here; the following theorem
supplies it from the actual run at a uniform starting threshold. -/
theorem rowOccurred_inherited_data_at_future {m : ℕ} (hm : 1 ≤ m) {a : ℝ}
    (horizon time : ℕ) (sample : AdaptiveQueries.Sample)
    (hinvariant : ∀ index < time, Nonempty (Invariant m a (run m horizon index sample)))
    (entry : Entry) (key : PieceId) (hoccurred : RowOccurred m horizon time sample entry)
    (hparent : entry.parent = some key) {last : ℕ} (horder : time ≤ last) :
    EntryData m (run m horizon last sample) entry key := by
  obtain ⟨index, hindex, hphase, row, hrow, heq⟩ := hoccurred
  obtain ⟨invariant⟩ := hinvariant index hindex
  obtain ⟨actual, hactual, ready⟩ := invariant.readiness.cut (Or.inr hphase)
  have hrows : actual = row := Option.some.inj (hactual.symm.trans hrow)
  subst actual
  have hparentActual : (run m horizon index sample).parent = some key := by
    rw [heq] at hparent
    exact hparent
  have hentry : entry = rowEntry row (some key) := by rw [heq, hparentActual]
  rw [hentry]
  exact ready_entry_data_at_future hm horizon sample (hindex.le.trans horder)
    invariant.certificate.core ready key hparentActual

theorem eventually_rowOccurred_inherited_data (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ horizon time sample entry key,
      RowOccurred m horizon time sample entry → entry.parent = some key →
      ∀ last : ℕ, time ≤ last → EntryData m (run m horizon last sample) entry key := by
  obtain ⟨m₀, hm₀, hinvariant⟩ := eventually_run_invariant a ha haUpper
  refine ⟨m₀, hm₀, ?_⟩
  intro m hm horizon time sample entry key hoccurred hparent last horder
  exact rowOccurred_inherited_data_at_future (hm₀.trans hm) horizon time sample
    (fun index _ => hinvariant m hm horizon index sample) entry key hoccurred hparent horder

/-- Literal inherited-source cost read from the current label and immutable
parent height; main and unavailable labels contribute zero. -/
def positionLoad (N : ℕ) (runtime : ConstructionRuntime.State) (index : ℕ) : ℝ :=
  match runtime.physical.labels index with
  | .inherited key => Jobs.fractionalLoad N (1 / (index : ℝ))
      ((runtime.physical.registry.records key).height - 1 / ((index : ℝ) + 1))
  | _ => 0

theorem positionLoad_nonneg (N : ℕ) (runtime : ConstructionRuntime.State) (index : ℕ) :
    0 ≤ positionLoad N runtime index := by
  unfold positionLoad
  split <;> first | exact Jobs.fractionalLoad_nonneg _ _ _ | exact le_rfl

theorem EntryData.entry_load_eq {m : ℕ} {runtime : ConstructionRuntime.State} {entry : Entry} {key : PieceId}
    (h : EntryData m runtime entry key) (N : ℕ) :
    entry.load N = ∑ index ∈ entry.members, positionLoad N runtime index := by
  apply Finset.sum_congr rfl
  intro index hindex
  simp only [positionLoad, (h.2.2.2.2 index hindex).1, h.2.2.1]

theorem eventually_rowOccurred_inherited_load (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ horizon time sample entry key,
      RowOccurred m horizon time sample entry → entry.parent = some key → ∀ last : ℕ, time ≤ last →
      ∀ N : ℕ, entry.load N = ∑ index ∈ entry.members, positionLoad N (run m horizon last sample) index := by
  obtain ⟨m₀, hm₀, hdata⟩ := eventually_rowOccurred_inherited_data a ha haUpper
  refine ⟨m₀, hm₀, ?_⟩
  intro m hm horizon time sample entry key hoccurred hparent last horder N
  exact (hdata m hm horizon time sample entry key hoccurred hparent last horder).entry_load_eq N

end

end TailPacking.RuntimeInherited
