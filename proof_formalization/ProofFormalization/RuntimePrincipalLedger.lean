import ProofFormalization.PrincipalLedgerTransactions
import ProofFormalization.PhysicalBudgetTrace
import ProofFormalization.MainGroupLoads

namespace TailPacking.PrincipalLedger

open Set PackingState Scheduling
noncomputable section
set_option maxHeartbeats 800000

/-- Each entry is an actually executed row. `none` denotes a main row. -/
structure Entry where
  members : Finset ℕ
  height : ℝ
  parent : Option PieceId

def rowEntry (row : RowOperation.PrescribedRow) (parent : Option PieceId) : Entry :=
  ⟨rowMembers row, row.H, parent⟩

def Entry.load (entry : Entry) (N : ℕ) : ℝ :=
  ∑ i ∈ entry.members, Jobs.fractionalLoad N (1 / (i : ℝ)) (entry.height - 1 / ((i : ℝ) + 1))

def entriesLoad (entries : List Entry) (N : ℕ) : ℝ := (entries.map (fun entry => entry.load N)).sum

/-- Unlike a purely geometric trace, bookkeeping retains the registered key set
and actual width/height metadata. This suffices to preserve every reservation exactly. -/
inductive Trace (m : ℕ) : Physical.State → List Entry → Prop
  | initial : Trace m (Physical.State.initial m) []
  | bookkeeping {before : Physical.State} {entries : List Entry} (previous : Trace m before entries)
      (after : Physical.State) (hgeometry : after.geometry = before.geometry)
      (hregistered : after.registry.registered = before.registry.registered)
      (hpersist : before.registry.Persists after.registry) : Trace m after entries
  | main {before : Physical.State} {entries : List Entry} (previous : Trace m before entries)
      (core : before.Core m) (row : RowOperation.PrescribedRow)
      (hfit : row.H ≤ (before.geometry.rectangles .primary).longSide)
      (hunused : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ before.geometry.active)
      (hindices : ∀ j < row.demand, 16 ≤ row.indices j)
      (heligible : ∀ j < row.demand, row.indices j ∈ Windows.admissible row.H)
      (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) (nextMain : ℕ) :
      Trace m (before.commitMain row hfit theta ht₀ ht₁ nextMain) (rowEntry row none :: entries)
  | inherited {before : Physical.State} {entries : List Entry} (previous : Trace m before entries)
      (core : before.Core m) (parent : PieceId) (hparent : parent.IsJob)
      (row : RowOperation.PrescribedRow)
      (hunused : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ before.geometry.active)
      (hindices : ∀ j < row.demand, 16 ≤ row.indices j)
      (heligible : ∀ j < row.demand, row.indices j ∈ Windows.admissible row.H)
      (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) :
      Trace m (before.commitInherited parent row theta ht₀ ht₁) (rowEntry row (some parent) :: entries)

/-- Principal records and materialized source tiles coincide on an actual registration trace.
The reverse implication is proved here; it is not assumed as a field of Core. -/
def SourcesExact (state : Physical.State) : Prop :=
  ∀ n, PieceId.principal n ∈ state.registry.registered ↔ PieceId.tile n ∈ state.geometry.active

theorem Trace.sourcesExact {m : ℕ} {state : Physical.State} {entries : List Entry}
    (trace : Trace m state entries) : SourcesExact state := by
  induction trace with
  | initial =>
      intro n
      simp [Physical.State.initial, Registry.empty, PackingState.State.initial]
  | @bookkeeping before entries previous after hgeometry hregistered hpersist ih =>
      intro n
      rw [hregistered, hgeometry]
      exact ih n
  | @main before entries previous core row hfit hunused hindices heligible theta ht₀ ht₁ nextMain ih =>
      intro n
      have hr := Registry.main_transaction_registered_principal core.waiting core.registered_sources row
        hunused _ hfit (before.geometry.rectangles .primary).x (before.geometry.rectangles .primary).y
          (before.geometry.rectangles .primary).shortOrientation theta ht₀ ht₁ before.cursor n
      change PieceId.principal n ∈ (before.registry.registerGeometry
        (before.mainGeometry row hfit theta ht₀ ht₁) before.cursor).registered ↔
          PieceId.principal n ∈ before.registry.registered ∨ n ∈ rowMembers row at hr
      change PieceId.principal n ∈ (before.registry.registerGeometry
        (before.mainGeometry row hfit theta ht₀ ht₁) before.cursor).registered ↔
          PieceId.tile n ∈ (before.mainGeometry row hfit theta ht₀ ht₁).active
      rw [hr, Physical.State.mainGeometry_tile_mem_iff, ih n]
  | @inherited before entries previous core parent hparent row hunused hindices heligible theta ht₀ ht₁ ih =>
      intro n
      have hr := Registry.inherited_transaction_registered_principal core.waiting core.registered_sources parent row
        hunused (before.geometry.rectangles parent).x (before.geometry.rectangles parent).y
          (before.geometry.rectangles parent).longOrientation theta ht₀ ht₁ before.cursor n
      change PieceId.principal n ∈ ((before.registry.activate parent).registerGeometry
        (before.inheritedGeometry parent row theta ht₀ ht₁) before.cursor).registered ↔
          PieceId.principal n ∈ before.registry.registered ∨ n ∈ rowMembers row at hr
      change PieceId.principal n ∈ ((before.registry.activate parent).registerGeometry
        (before.inheritedGeometry parent row theta ht₀ ht₁) before.cursor).registered ↔
          PieceId.tile n ∈ (before.inheritedGeometry parent row theta ht₀ ht₁).active
      rw [hr, Physical.State.inheritedGeometry_tile_mem_iff before parent hparent, ih n]

/-- The checked principal ledger is exactly the sum of all actual row-produced principal loads. -/
theorem Trace.principalLoad_eq {m : ℕ} {state : Physical.State} {entries : List Entry}
    (trace : Trace m state entries) (N : ℕ) : state.registry.principalLoad N = entriesLoad entries N := by
  induction trace with
  | initial => simp [Physical.State.initial, Registry.empty, Registry.principalLoad, entriesLoad]
  | @bookkeeping before entries previous after hgeometry hregistered hpersist ih =>
      exact (Registry.principalLoad_eq_of_persists hpersist hregistered N).trans ih
  | @main before entries previous core row hfit hunused hindices heligible theta ht₀ ht₁ nextMain ih =>
      have h := Registry.main_transaction_principalLoad core.waiting core.registered_sources row
        hunused hindices heligible _ hfit (before.geometry.rectangles .primary).x (before.geometry.rectangles .primary).y
          (before.geometry.rectangles .primary).shortOrientation theta ht₀ ht₁ before.cursor N
      change (before.registry.registerGeometry (before.mainGeometry row hfit theta ht₀ ht₁) before.cursor).principalLoad N = _
      change (before.registry.registerGeometry (before.mainGeometry row hfit theta ht₀ ht₁) before.cursor).principalLoad N =
        before.registry.principalLoad N + _ at h
      rw [h, ih]
      simp [entriesLoad, rowEntry, Entry.load, add_comm]
  | @inherited before entries previous core parent hparent row hunused hindices heligible theta ht₀ ht₁ ih =>
      have h := Registry.inherited_transaction_principalLoad core.waiting core.registered_sources parent row
        hunused hindices heligible (before.geometry.rectangles parent).x (before.geometry.rectangles parent).y
          (before.geometry.rectangles parent).longOrientation theta ht₀ ht₁ before.cursor N
      change ((before.registry.activate parent).registerGeometry
        (before.inheritedGeometry parent row theta ht₀ ht₁) before.cursor).principalLoad N = _
      change ((before.registry.activate parent).registerGeometry
        (before.inheritedGeometry parent row theta ht₀ ht₁) before.cursor).principalLoad N =
          before.registry.principalLoad N + _ at h
      rw [h, ih]
      simp [entriesLoad, rowEntry, Entry.load, add_comm]

def mainEntriesLoad (entries : List Entry) (N : ℕ) : ℝ :=
  ((entries.filter (fun entry => entry.parent.isNone)).map (fun entry => entry.load N)).sum

def inheritedEntriesLoad (entries : List Entry) (N : ℕ) : ℝ :=
  ((entries.filter (fun entry => entry.parent.isSome)).map (fun entry => entry.load N)).sum

theorem entriesLoad_split (entries : List Entry) (N : ℕ) :
    entriesLoad entries N = inheritedEntriesLoad entries N + mainEntriesLoad entries N := by
  induction entries with
  | nil => simp [entriesLoad, inheritedEntriesLoad, mainEntriesLoad]
  | cons entry entries ih =>
      cases hparent : entry.parent <;>
        simp [entriesLoad, inheritedEntriesLoad, mainEntriesLoad, hparent] at ih ⊢ <;> linarith

theorem Trace.principalLoad_split {m : ℕ} {state : Physical.State} {entries : List Entry}
    (trace : Trace m state entries) (N : ℕ) :
    state.registry.principalLoad N = inheritedEntriesLoad entries N + mainEntriesLoad entries N :=
  (trace.principalLoad_eq N).trans (entriesLoad_split entries N)

/-- The actual total row constructor produces precisely the group observable
used in the analytic estimates; the runtime fractional-part convention is explicit. -/
theorem checked_main_row_load (width : ℝ) (first : ℕ) (mark : ℝ) (members : Finset ℕ)
    (row : RowOperation.PrescribedRow)
    (hrow : CheckedRows.checkRow width
      (MainRows.markedHeight (first : ℝ) (ConstructionRuntime.heightMark first mark)) members = some row)
    (N : ℕ) :
    (rowEntry row none).load N =
      MainGroups.groupLoad N members (first : ℝ) (ConstructionRuntime.unitMark mark) := by
  have hd := CheckedRows.checkRow_some_data _ _ _ row hrow
  simp only [rowEntry, Entry.load, hd.2.2.1, hd.2.2.2.2.2,
    MainGroups.groupLoad, MainGroups.positionLoad, MainGroups.sampledHeight,
    MainGroups.clippedMark, MainGroups.markLength, ConstructionRuntime.heightMark]

theorem checked_main_row_load_of_mem (width : ℝ) (first : ℕ) (mark : ℝ)
    (hmark : mark ∈ Ico (0 : ℝ) 1) (members : Finset ℕ) (row : RowOperation.PrescribedRow)
    (hrow : CheckedRows.checkRow width
      (MainRows.markedHeight (first : ℝ) (ConstructionRuntime.heightMark first mark)) members = some row)
    (N : ℕ) : (rowEntry row none).load N = MainGroups.groupLoad N members (first : ℝ) mark := by
  rw [checked_main_row_load width first mark members row hrow N, ConstructionRuntime.unitMark_eq_of_mem hmark]

end
end TailPacking.PrincipalLedger
