import ProofFormalization.MainCommit
import ProofFormalization.EndpointExecutionHeight

/-!
# Actual physical traces and the sources of the ordinary-height budget

The trace records actual main-row members and activated principal sources.
Disjointness, nonrepetition, and all total bounds are proved from its steps.
-/

namespace TailPacking.PhysicalBudgets

open PackingState Scheduling EndpointForest

noncomputable section

structure MainRecord where
  members : Finset ℕ
  start : ℝ
  height : ℝ

instance : DecidableEq MainRecord := Classical.decEq _

def mainRecord (row : RowOperation.PrescribedRow) (start : ℝ) : MainRecord :=
  ⟨rowMembers row, start, row.H⟩

structure MainBound (a : ℝ) (record : MainRecord) : Prop where
  start_positive : 0 < record.start
  card_lower : (a / 2) * record.start ^ (1 / 2 : ℝ) ≤ (record.members.card : ℝ)
  member_upper : ∀ i ∈ record.members, (i : ℝ) ≤ 2 * record.start
  height_upper : record.height ≤ (3 / 2 : ℝ) / record.start

structure Data where
  mainRows : Finset MainRecord
  principalSources : Finset ℕ
  principalHeight : ℕ → ℝ

namespace Data

def empty : Data := ⟨∅, ∅, fun _ => 0⟩

def addMain (data : Data) (record : MainRecord) : Data :=
  { data with mainRows := insert record data.mainRows }

def addPrincipal (data : Data) (source : ℕ) (height : ℝ) : Data :=
  { data with
    principalSources := insert source data.principalSources
    principalHeight := Function.update data.principalHeight source height }

def totalHeight (data : Data) : ℝ :=
  (∑ row ∈ data.mainRows, row.height) + ∑ source ∈ data.principalSources, data.principalHeight source

end Data

/-- Only persistence of already activated records is needed for accounting.
Actual assignment and label updates can use the geometry-preserving step. -/
def RetiredPreserved (before after : Registry) : Prop :=
  ∀ key ∈ before.registered, (before.records key).started = true →
    key ∈ after.registered ∧ (after.records key).started = true

theorem retired_registerGeometry (registry : Registry) (state : PackingState.State) (created : ℕ) :
    RetiredPreserved registry (registry.registerGeometry state created) := by
  intro key hkey hstarted
  refine ⟨Finset.mem_union_left _ hkey, ?_⟩
  have hnot : key ∉ registry.newGeometryKeys state :=
    fun hnew => ((Registry.mem_newGeometryKeys registry state key).mp hnew).2.2 hkey
  simpa only [Registry.registerGeometry, Registry.extend_old_record registry _ _ hnot] using hstarted

theorem retired_activate (registry : Registry) (parent : PieceId) :
    RetiredPreserved registry (registry.activate parent) := by
  intro key hkey hstarted
  refine ⟨hkey, ?_⟩
  by_cases heq : key = parent
  · subst key
    exact Registry.activate_started registry parent
  · rw [Registry.activate_other_started registry heq]
    exact hstarted

theorem RetiredPreserved.trans {a b c : Registry} (hab : RetiredPreserved a b)
    (hbc : RetiredPreserved b c) : RetiredPreserved a c := by
  intro key hkey hs
  exact hbc key (hab key hkey hs).1 (hab key hkey hs).2

theorem mainBound_nonempty {a : ℝ} (ha : 0 < a) {record : MainRecord} (h : MainBound a record) :
    record.members.Nonempty := by
  have hpos : 0 < (a / 2) * record.start ^ (1 / 2 : ℝ) := by positivity [h.start_positive]
  have hc : 0 < (record.members.card : ℝ) := hpos.trans_le h.card_lower
  exact Finset.card_pos.mp (by exact_mod_cast hc)

theorem inherited_indices_fresh {m : ℕ} {state : Physical.State} (h : state.Core m)
    (parent : PieceId) (hjob : parent.IsJob) (hactive : parent ∈ state.geometry.active)
    (row : RowOperation.PrescribedRow)
    (hassigned : (state.registry.records parent).assignment = some (rowMembers row)) :
    ∀ j < row.demand, PieceId.tile (row.indices j) ∉ state.geometry.active := by
  have hp := (h.waiting parent hjob).1.mp hactive
  intro j hj
  exact Registry.unstarted_assignment_tiles_fresh h.labels_respected h.materialized_sources h.main_labels
    hp.1 hp.2 hassigned _ ((mem_rowMembers row _).mpr ⟨⟨j, hj⟩, rfl⟩)

inductive Trace (m : ℕ) (a : ℝ) : Physical.State → Data → Prop
  | initial : Trace m a (Physical.State.initial m) Data.empty
  | bookkeeping {before : Physical.State} {data : Data} (previous : Trace m a before data)
      (after : Physical.State) (hgeometry : after.geometry = before.geometry)
      (hpersist : RetiredPreserved before.registry after.registry) : Trace m a after data
  | main {state : Physical.State} {data : Data} (previous : Trace m a state data)
      (core : state.Core m) (hprimary : PieceId.primary ∈ state.geometry.active)
      (row : RowOperation.PrescribedRow) (start : ℝ) (bound : MainBound a (mainRecord row start))
      (hwidth : row.W = (state.geometry.rectangles .primary).shortSide)
      (hfit : row.H ≤ (state.geometry.rectangles .primary).longSide)
      (hbefore : ∀ i ∈ state.mainReserved, i < state.cursor)
      (hfuture : ∀ j < row.demand, state.cursor ≤ row.indices j)
      (hmain : ∀ j < row.demand, state.labels (row.indices j) = .main)
      (theta : ℝ) (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ))
      (hreserve : (1 / 8 : ℝ) * row.H ^ (5 / 4 : ℝ) ≤ row.endpoint)
      (hendpoint : row.endpoint ≤ (1 + Geometry.eta) * row.H) (nextMain : ℕ) :
      Trace m a (state.commitMain row hfit theta (by linarith) (by linarith) nextMain)
        (data.addMain (mainRecord row start))
  | principal {state : Physical.State} {data : Data} (previous : Trace m a state data)
      (core : state.Core m) (source : ℕ) (hactive : PieceId.principal source ∈ state.geometry.active)
      (row : RowPacking.ProcessedRow)
      (hassigned : (state.registry.records (.principal source)).assignment = some (rowMembers (.ofProcessed row)))
      (hwidth : row.W = (state.geometry.rectangles (.principal source)).longSide)
      (hheight : row.H = (state.geometry.rectangles (.principal source)).shortSide)
      (theta : ℝ) (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ)) :
      Trace m a (state.commitInherited (.principal source) (.ofProcessed row) theta (by linarith) (by linarith))
        (data.addPrincipal source row.H)
  | endpoint {state : Physical.State} {data : Data} (previous : Trace m a state data)
      (core : state.Core m) (parentId : ℕ) (hactive : PieceId.endpoint parentId ∈ state.geometry.active)
      (row : RowPacking.ProcessedRow)
      (hassigned : (state.registry.records (.endpoint parentId)).assignment = some (rowMembers (.ofProcessed row)))
      (hwidth : row.W = (state.geometry.rectangles (.endpoint parentId)).longSide)
      (hheight : row.H = (state.geometry.rectangles (.endpoint parentId)).shortSide)
      (theta : ℝ) (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ)) :
      Trace m a (state.commitInherited (.endpoint parentId) (.ofProcessed row) theta (by linarith) (by linarith)) data

structure Statistics (m : ℕ) (a : ℝ) (state : Physical.State) (data : Data) : Prop where
  main_live : ∀ r ∈ data.mainRows, ∀ i ∈ r.members, PieceId.tile i ∈ state.geometry.active
  main_disjoint : Set.PairwiseDisjoint (↑data.mainRows) MainRecord.members
  main_bound : ∀ r ∈ data.mainRows, MainBound a r
  main_lower : ∀ r ∈ data.mainRows, ∀ i ∈ r.members, m ≤ i
  principal_retired : ∀ source ∈ data.principalSources,
    PieceId.principal source ∈ state.registry.registered ∧
      (state.registry.records (.principal source)).started = true
  principal_lower : ∀ source ∈ data.principalSources, m ≤ source
  principal_height : ∀ source ∈ data.principalSources,
    data.principalHeight source ≤ (11 / 10 : ℝ) * (source : ℝ) ^ (-(5 / 4 : ℝ))

theorem Statistics.main_fresh {m : ℕ} {a : ℝ} {state : Physical.State} {data : Data}
    (stats : Statistics m a state data) (ha : 0 < a)
    (row : RowOperation.PrescribedRow) (start : ℝ) (hbound : MainBound a (mainRecord row start))
    (hfresh : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ state.geometry.active) :
    mainRecord row start ∉ data.mainRows := by
  intro hmem
  obtain ⟨i, hi⟩ := mainBound_nonempty ha hbound
  have hlive := stats.main_live _ hmem i hi
  obtain ⟨j, rfl⟩ := (mem_rowMembers row i).mp hi
  exact hfresh j j.isLt hlive

theorem Statistics.principal_fresh {m : ℕ} {a : ℝ} {state : Physical.State} {data : Data}
    (stats : Statistics m a state data) (core : state.Core m)
    (source : ℕ) (hactive : PieceId.principal source ∈ state.geometry.active) :
    source ∉ data.principalSources := by
  intro hmem
  have hs := (stats.principal_retired source hmem).2
  have hn := ((core.waiting (.principal source) (by trivial)).1.mp hactive).2
  rw [hs] at hn
  cases hn

namespace Statistics

theorem transport {m : ℕ} {a : ℝ} {before after : Physical.State} {data : Data}
    (stats : Statistics m a before data)
    (htiles : ∀ i, PieceId.tile i ∈ before.geometry.active → PieceId.tile i ∈ after.geometry.active)
    (hpersist : RetiredPreserved before.registry after.registry) : Statistics m a after data := by
  refine ⟨fun r hr i hi => htiles i (stats.main_live r hr i hi), stats.main_disjoint,
    stats.main_bound, stats.main_lower, ?_, stats.principal_lower, stats.principal_height⟩
  intro source hs
  exact hpersist _ (stats.principal_retired source hs).1 (stats.principal_retired source hs).2

theorem addMain {m : ℕ} {a : ℝ} {before after : Physical.State} {data : Data}
    (stats : Statistics m a before data) (row : RowOperation.PrescribedRow) (start : ℝ)
    (hbound : MainBound a (mainRecord row start))
    (hfresh : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ before.geometry.active)
    (hnew : ∀ i ∈ rowMembers row, PieceId.tile i ∈ after.geometry.active)
    (hlower : ∀ i ∈ rowMembers row, m ≤ i)
    (htiles : ∀ i, PieceId.tile i ∈ before.geometry.active → PieceId.tile i ∈ after.geometry.active)
    (hpersist : RetiredPreserved before.registry after.registry) :
    Statistics m a after (data.addMain (mainRecord row start)) := by
  have old := stats.transport htiles hpersist
  refine ⟨?_, ?_, ?_, ?_, old.principal_retired, old.principal_lower, old.principal_height⟩
  · intro r hr i hi
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hnew i hi
    · exact old.main_live r hr i hi
  · change Set.PairwiseDisjoint (↑(insert (mainRecord row start) data.mainRows)) MainRecord.members
    rw [Finset.coe_insert]
    apply stats.main_disjoint.insert
    intro r hr _
    apply Finset.disjoint_left.mpr
    intro i hiNew hiOld
    obtain ⟨j, rfl⟩ := (mem_rowMembers row i).mp hiNew
    exact hfresh j j.isLt (stats.main_live r hr _ hiOld)
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hbound
    · exact old.main_bound r hr
  · intro r hr i hi
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hlower i hi
    · exact old.main_lower r hr i hi

theorem addPrincipal {m : ℕ} {a : ℝ} {before after : Physical.State} {data : Data}
    (stats : Statistics m a before data) (source : ℕ) (height : ℝ)
    (hfresh : source ∉ data.principalSources)
    (hretired : PieceId.principal source ∈ after.registry.registered ∧
      (after.registry.records (.principal source)).started = true)
    (hlower : m ≤ source)
    (hheight : height ≤ (11 / 10 : ℝ) * (source : ℝ) ^ (-(5 / 4 : ℝ)))
    (htiles : ∀ i, PieceId.tile i ∈ before.geometry.active → PieceId.tile i ∈ after.geometry.active)
    (hpersist : RetiredPreserved before.registry after.registry) :
    Statistics m a after (data.addPrincipal source height) := by
  have old := stats.transport htiles hpersist
  refine ⟨old.main_live, old.main_disjoint, old.main_bound, old.main_lower, ?_, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hretired
    · exact old.principal_retired i hi
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hlower
    · exact old.principal_lower i hi
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simpa only [Data.addPrincipal, Function.update_self] using hheight
    · have hne : i ≠ source := fun heq => hfresh (heq ▸ hi)
      simpa only [Data.addPrincipal, Function.update_of_ne hne] using old.principal_height i hi

end Statistics

namespace Trace

theorem statistics {m : ℕ} {a : ℝ} {state : Physical.State} {data : Data}
    (trace : Trace m a state data) : Statistics m a state data := by
  induction trace with
  | initial =>
      constructor <;> simp [Data.empty, Set.PairwiseDisjoint, Set.Pairwise]
  | bookkeeping previous after hgeometry hpersist ih =>
      apply ih.transport _ hpersist
      intro i hi
      rw [hgeometry]
      exact hi
  | @main before data previous core hprimary row start bound hwidth hfit hbefore hfuture hmain theta htLower htUpper hreserve hendpoint nextMain ih =>
      have hfresh : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ before.geometry.active := by
        intro j hj
        exact Registry.future_main_tiles_fresh core.labels_respected core.materialized_sources hbefore
          (hfuture j hj) (hmain j hj)
      apply ih.addMain row start bound hfresh
      · intro i hi
        exact (Physical.State.mainGeometry_tile_mem_iff before row hfit theta (by linarith) (by linarith) i).mpr (Or.inr hi)
      · intro i hi
        obtain ⟨j, rfl⟩ := (mem_rowMembers row i).mp hi
        exact core.cursor_lower.trans (hfuture j j.isLt)
      · intro i hi
        exact (Physical.State.mainGeometry_tile_mem_iff before row hfit theta (by linarith) (by linarith) i).mpr (Or.inl hi)
      · exact retired_registerGeometry before.registry _ before.cursor
  | @principal before data previous core source hactive row hassigned hwidth hheight theta htLower htUpper ih =>
      have hregistered := ((core.waiting (.principal source) (by trivial)).1.mp hactive).1
      have hpersist : RetiredPreserved before.registry
          (before.commitInherited (.principal source) (.ofProcessed row) theta (by linarith) (by linarith)).registry :=
        (retired_activate before.registry (.principal source)).trans
          (retired_registerGeometry (before.registry.activate (.principal source)) _ before.cursor)
      apply ih.addPrincipal source row.H (ih.principal_fresh core source hactive)
      · exact retired_registerGeometry (before.registry.activate (.principal source)) _ before.cursor
          (.principal source) hregistered (Registry.activate_started before.registry _)
      · exact core.no_earlier source (core.source_tracked source hactive)
      · rw [hheight]
        exact (core.job_geometry.principal_gap_profile hactive).2
      · intro i hi
        exact (Physical.State.inheritedGeometry_tile_mem_iff before (.principal source) (by trivial)
          (.ofProcessed row) theta (by linarith) (by linarith) i).mpr (Or.inl hi)
      · exact hpersist
  | @endpoint before data previous core parentId hactive row hassigned hwidth hheight theta htLower htUpper ih =>
      apply ih.transport
      · intro i hi
        exact (Physical.State.inheritedGeometry_tile_mem_iff before (.endpoint parentId) (by trivial)
          (.ofProcessed row) theta (by linarith) (by linarith) i).mpr (Or.inl hi)
      · exact (retired_activate before.registry (.endpoint parentId)).trans
          (retired_registerGeometry (before.registry.activate (.endpoint parentId)) _ before.cursor)

end Trace

namespace Data

theorem totalHeight_addMain (data : Data) (record : MainRecord) (hfresh : record ∉ data.mainRows) :
    (data.addMain record).totalHeight = data.totalHeight + record.height := by
  simp only [totalHeight, addMain, Finset.sum_insert hfresh]
  ring

theorem totalHeight_addPrincipal (data : Data) (source : ℕ) (height : ℝ)
    (hfresh : source ∉ data.principalSources) :
    (data.addPrincipal source height).totalHeight = data.totalHeight + height := by
  have hsum : (∑ i ∈ data.principalSources, Function.update data.principalHeight source height i) =
      ∑ i ∈ data.principalSources, data.principalHeight i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ source := fun heq => hfresh (heq ▸ hi)
    exact Function.update_of_ne hne _ _
  simp only [totalHeight, addPrincipal, Finset.sum_insert hfresh, Function.update_self, hsum]
  ring

end Data

namespace Trace

/-- The forest and address map are constructed from the actual physical
trace. The ordinary-height equality is proved from each real increment. -/
theorem actual_forest {m : ℕ} {a : ℝ} {state : Physical.State} {data : Data}
    (ha : 0 < a) (trace : Trace m a state data) :
    ∃ forest, AccountedExecution (Physical.State.initial m).geometry state.geometry forest ∧
      Nonempty (WaitingMap state.geometry forest) ∧ ordinaryHeight forest = data.totalHeight := by
  induction trace with
  | initial =>
      exact ⟨[], .initial, ⟨WaitingMap.initial _ _⟩, by simp [ordinaryHeight, Data.totalHeight, Data.empty]⟩
  | bookkeeping previous after hgeometry hpersist ih =>
      obtain ⟨forest, execution, mapping, hheight⟩ := ih
      exact ⟨forest, hgeometry ▸ execution, hgeometry ▸ mapping, hheight⟩
  | @main before data previous core hprimary row start bound hwidth hfit hbefore hfuture hmain theta htLower htUpper hreserve hendpoint nextMain ih =>
      obtain ⟨forest, execution, ⟨mapping⟩, hheight⟩ := ih
      have hfresh : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ before.geometry.active := by
        intro j hj
        exact Registry.future_main_tiles_fresh core.labels_respected core.materialized_sources hbefore
          (hfuture j hj) (hmain j hj)
      have hnew := process_main execution mapping core.source_tracked before.registry.registered hprimary row hfit
        theta htLower htUpper hwidth hreserve hendpoint hfresh
      refine ⟨_, hnew.1, hnew.2, ?_⟩
      rw [Data.totalHeight_addMain data _ (previous.statistics.main_fresh ha row start bound hfresh), ← hheight]
      simp [ordinaryHeight, OrdinaryTree.create, mainRecord]
  | @principal before data previous core source hactive row hassigned hwidth hheight theta htLower htUpper ih =>
      obtain ⟨forest, execution, ⟨mapping⟩, htotal⟩ := ih
      have hfresh := inherited_indices_fresh core (.principal source) (by trivial) hactive (.ofProcessed row) hassigned
      have hreserve : (1 / 8 : ℝ) * row.H ^ (5 / 4 : ℝ) ≤ row.endpoint := by
        have h := row.endpoint_reserve
        linarith
      have hnew := process_principal execution mapping core.source_tracked before.registry.registered source hactive
        (.ofProcessed row) theta htLower htUpper hwidth hheight hreserve row.endpoint_small hfresh
      refine ⟨_, hnew.1, hnew.2, ?_⟩
      rw [Data.totalHeight_addPrincipal data source row.H (previous.statistics.principal_fresh core source hactive), ← htotal]
      simp [ordinaryHeight, OrdinaryTree.create, RowOperation.PrescribedRow.ofProcessed]
  | @endpoint before data previous core parentId hactive row hassigned hwidth hheight theta htLower htUpper ih =>
      obtain ⟨forest, execution, ⟨mapping⟩, htotal⟩ := ih
      have hfresh := inherited_indices_fresh core (.endpoint parentId) (by trivial) hactive (.ofProcessed row) hassigned
      obtain ⟨afterForest, hnew, hmap, hsum⟩ := process_endpoint_accounted_height execution mapping core.source_tracked
        before.registry.registered parentId hactive row theta htLower htUpper hwidth hheight hfresh
      exact ⟨afterForest, hnew, hmap, hsum.trans htotal⟩

theorem ordinary_height_bound {m : ℕ} {a : ℝ} {state : Physical.State} {data : Data}
    (hm : 1 ≤ m) (ha : 0 < a) (trace : Trace m a state data) :
    data.totalHeight ≤ GlobalBudgets.ordinaryHeightEnvelope (a / 2) (3 / 2) m := by
  have stats := trace.statistics
  exact GlobalBudgets.ordinary_height_sum data.mainRows MainRecord.members MainRecord.start MainRecord.height
    data.principalSources data.principalHeight (by exact_mod_cast hm) (by linarith) (by norm_num)
    stats.main_disjoint (fun r hr => (stats.main_bound r hr).start_positive)
    (fun r hr => (stats.main_bound r hr).card_lower)
    (fun r hr i hi => ⟨by exact_mod_cast stats.main_lower r hr i hi, (stats.main_bound r hr).member_upper i hi⟩)
    (fun r hr => (stats.main_bound r hr).height_upper)
    (fun i hi => by exact_mod_cast stats.principal_lower i hi) stats.principal_height

/-- Both cut and currently waiting endpoint budgets follow from the actual
trace, without any cut or ordinary-total budget among its hypotheses. -/
theorem actual_budget {m : ℕ} {a : ℝ} {state : Physical.State} {data : Data}
    (hm : 1 ≤ m) (ha : 0 < a) (trace : Trace m a state data) :
    ∃ forest, AccountedExecution (Physical.State.initial m).geometry state.geometry forest ∧
      Nonempty (WaitingMap state.geometry forest) ∧
      ordinaryHeight forest = data.totalHeight ∧
      ordinaryHeight forest ≤ GlobalBudgets.ordinaryHeightEnvelope (a / 2) (3 / 2) m ∧
      cutSum forest ≤ 18 * GlobalBudgets.ordinaryHeightEnvelope (a / 2) (3 / 2) m ∧
      (∑ i ∈ PrimaryAreaBounds.endpointIds state.geometry,
        ((state.geometry.rectangles (.endpoint i)).width + (state.geometry.rectangles (.endpoint i)).height)) ≤
        55 * GlobalBudgets.ordinaryHeightEnvelope (a / 2) (3 / 2) m := by
  obtain ⟨forest, execution, mapping, hsum⟩ := trace.actual_forest ha
  have htotal := hsum.trans_le (trace.ordinary_height_bound hm ha)
  have hcut := (forest_budgets forest).1.trans (mul_le_mul_of_nonneg_left htotal (by norm_num : (0 : ℝ) ≤ 18))
  have hendpoint := execution.square_endpoint_budget (by unfold tailSide; positivity)
  refine ⟨forest, execution, mapping, hsum, htotal, hcut, ?_⟩
  exact hendpoint.trans (mul_le_mul_of_nonneg_left htotal (by norm_num : (0 : ℝ) ≤ 55))

theorem endpoint_budget {m : ℕ} {a : ℝ} {state : Physical.State} {data : Data}
    (hm : 1 ≤ m) (ha : 0 < a) (trace : Trace m a state data) :
    (∑ i ∈ PrimaryAreaBounds.endpointIds state.geometry,
      ((state.geometry.rectangles (.endpoint i)).width + (state.geometry.rectangles (.endpoint i)).height)) ≤
      55 * GlobalBudgets.ordinaryHeightEnvelope (a / 2) (3 / 2) m := by
  obtain ⟨_, _, _, _, _, _, h⟩ := trace.actual_budget hm ha
  exact h

theorem eventually_endpoint_budget (a : ℝ) (ha : 0 < a) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ state data, Trace m a state data →
      (∑ i ∈ PrimaryAreaBounds.endpointIds state.geometry,
        ((state.geometry.rectangles (.endpoint i)).width + (state.geometry.rectangles (.endpoint i)).height)) <
        Reservoir.endpointBudget / 2 := by
  obtain ⟨m₀, hm₀, hsmall⟩ := GlobalBudgets.eventually_endpoint_budget_small (a / 2) (3 / 2)
  refine ⟨m₀, hm₀, ?_⟩
  intro m hm state data trace
  have h := trace.endpoint_budget (hm₀.trans hm) ha
  have henvelope : 0 ≤ GlobalBudgets.ordinaryHeightEnvelope (a / 2) (3 / 2) m := by
    unfold GlobalBudgets.ordinaryHeightEnvelope
    positivity
  have hsmallNow := hsmall m hm
  linarith

end Trace

/-- The local budget certificate is supplied by the actual greedy main-row
construction; neither the cardinality nor the two-bin span is postulated. -/
theorem mainBound_of_batch {main : Set ℕ} {m S : ℕ} {a W U : ℝ}
    (batch : MainRows.MainRowBatch main m S a W)
    (hUlower : 1 + MainRows.heightMargin (S : ℝ) ≤ U)
    (hUupper : U ≤ 11 / 10 - MainRows.heightMargin (S : ℝ)) :
    MainBound a (mainRecord (batch.toPrescribedRow hUlower hUupper) S) := by
  have hmembers : rowMembers (batch.toPrescribedRow hUlower hUupper) = batch.members := rfl
  refine ⟨lt_of_lt_of_le (by norm_num) batch.scale.large, ?_, ?_, ?_⟩
  · change (a / 2) * (S : ℝ) ^ (1 / 2 : ℝ) ≤ (rowMembers (batch.toPrescribedRow hUlower hUupper)).card
    rw [hmembers]
    exact batch.members_card_lower
  · intro i hi
    change i ∈ rowMembers (batch.toPrescribedRow hUlower hUupper) at hi
    rw [hmembers] at hi
    exact (batch.member_bounds hi).2.2.2
  · exact (MainRows.marked_height_bounds batch.height_scale hUlower hUupper).2

/-- Moving the physical cursor changes neither geometry nor retired records. -/
theorem Trace.advance {m : ℕ} {a : ℝ} {state : Physical.State} {data : Data}
    (trace : Trace m a state data) : Trace m a state.advance data :=
  .bookkeeping trace state.advance rfl (fun _ hkey hstarted => ⟨hkey, hstarted⟩)

/-- Actual greedy batches discharge the local cardinality, span, height,
reserve, label, and future-index conditions of the main trace constructor. -/
theorem Trace.main_batch {m seed S : ℕ} {a U : ℝ} {state : Physical.State} {data : Data}
    (trace : Trace m a state data) (core : state.Core m)
    (hprimary : PieceId.primary ∈ state.geometry.active)
    (batch : MainRows.MainRowBatch {i | state.labels i = .main} seed S a
      (state.geometry.rectangles .primary).shortSide)
    (hUlower : 1 + MainRows.heightMargin (S : ℝ) ≤ U)
    (hUupper : U ≤ 11 / 10 - MainRows.heightMargin (S : ℝ))
    (hcursor : state.cursor ≤ S)
    (hfit : MainRows.markedHeight (S : ℝ) U ≤ (state.geometry.rectangles .primary).longSide)
    (hbefore : ∀ i ∈ state.mainReserved, i < state.cursor)
    (theta : ℝ) (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ)) :
    Trace m a
      (state.commitMain (batch.toPrescribedRow hUlower hUupper) hfit theta (by linarith) (by linarith)
        (batch.indices batch.selection.count))
      (data.addMain (mainRecord (batch.toPrescribedRow hUlower hUupper) S)) := by
  have he := batch.marked_endpoint_bounds hUlower hUupper
  have hH := (MainRows.marked_height_bounds batch.height_scale hUlower hUupper).1
  apply Trace.main trace core hprimary (batch.toPrescribedRow hUlower hUupper) S
    (mainBound_of_batch batch hUlower hUupper) rfl hfit hbefore
  · intro j hj
    change state.cursor ≤ batch.indices j
    have hjmem : batch.indices j ∈ batch.members := Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    exact hcursor.trans (batch.member_bounds hjmem).1
  · intro j hj
    have hjmem : batch.indices j ∈ batch.members := Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    exact (batch.member_bounds hjmem).2.1
  · exact htLower
  · exact htUpper
  · exact he.1.le
  · change (batch.toPrescribedRow hUlower hUupper).endpoint ≤
      (1 + Geometry.eta) * MainRows.markedHeight (S : ℝ) U
    norm_num [Geometry.eta]
    linarith [he.2]


end

end TailPacking.PhysicalBudgets
