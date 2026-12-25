import ProofFormalization.NewJobScale
import ProofFormalization.PhysicalBudgetBookkeeping

/-!
# Automatic analytic scales and deadlines for actual new jobs

A single uniform threshold supplies both inherited/main creation bounds and
all small-height/window conditions. Registry updates introduce only actual
new geometric jobs, a fact proved from the old waiting correspondence.
-/

namespace TailPacking.AutomaticJobCreation

open Set Filter PackingState Scheduling

noncomputable section

def InheritedCreationBound (N : ℕ) : Prop :=
    ∀ (state : State) (forbidden : Finset PieceId) (parent : PieceId)
      (row : RowOperation.PrescribedRow) (x y : ℝ) (swapped : Bool) (theta : ℝ)
      (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ)),
      (∀ j < row.demand, N ≤ row.indices j) → (N : ℝ) * row.H ≤ (11 / 10 : ℝ) →
      row.endpoint ≤ (1 + Geometry.eta) * row.H →
      (RowOperation.startAndSplit state forbidden parent row x y swapped theta (by linarith) (by linarith)).JobGeometry →
      ∀ key ∈ RowOperation.newJobs state forbidden parent row x y swapped,
        (N : ℝ) * ((RowOperation.startAndSplit state forbidden parent row x y swapped theta
          (by linarith) (by linarith)).rectangles key).shortSide ≤ (3 / 4 : ℝ)

def MainCreationBound (N : ℕ) : Prop :=
    ∀ (state : State) (forbidden : Finset PieceId)
      (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
      (x y : ℝ) (swapped : Bool) (theta : ℝ)
      (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ)),
      (∀ j < row.demand, N ≤ row.indices j) → (N : ℝ) * row.H ≤ (11 / 10 : ℝ) →
      row.endpoint ≤ (1 + Geometry.eta) * row.H →
      (MainRowOperation.startAndSplit state forbidden row longSide hfit x y swapped theta (by linarith) (by linarith)).JobGeometry →
      ∀ key ∈ MainRowOperation.newJobs state forbidden row longSide hfit x y swapped,
        (N : ℝ) * ((MainRowOperation.startAndSplit state forbidden row longSide hfit x y swapped theta
          (by linarith) (by linarith)).rectangles key).shortSide ≤ (3 / 4 : ℝ)

theorem eventually_parent_window_bound :
    ∀ᶠ N : ℕ in atTop, ∀ H : ℝ, H ≤ Windows.windowFunction (11 / 10) N →
      (N : ℝ) * H ≤ (11 / 10 : ℝ) ∧ H ≤ 1 := by
  have ht := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
    tendsto_natCast_atTop_atTop).const_mul (11 / 10 : ℝ)
  simp only [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const (show (0 : ℝ) < 1 / 10 by norm_num), eventually_ge_atTop 2]
    with N hsmall hN
  intro H hH
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNtwo : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (N : ℝ) * (N : ℝ) ^ (-(5 / 4 : ℝ)) = (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have h := Real.rpow_add hNpos 1 (-(5 / 4 : ℝ))
    norm_num at h
    exact h.symm
  have hrec : 1 / ((N : ℝ) + 1) ≤ 1 / (N : ℝ) :=
    one_div_le_one_div_of_le hNpos (by linarith)
  have hrecProduct := (le_div_iff₀ hNpos).mp hrec
  have hprod := mul_le_mul_of_nonneg_left hH hNpos.le
  dsimp [Windows.windowFunction] at hprod
  change (11 / 10 : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) < 1 / 10 at hsmall
  have hNH : (N : ℝ) * H ≤ (11 / 10 : ℝ) := by nlinarith
  refine ⟨hNH, ?_⟩
  by_contra hnot
  have hHone : 1 < H := lt_of_not_ge hnot
  nlinarith

theorem eventually_parent_scale :
    ∀ᶠ N : ℕ in atTop, ∀ H : ℝ, 0 < H → H ≤ Windows.windowFunction (11 / 10) N →
      InheritedRows.InheritedScale H := by
  obtain ⟨delta, hdelta, hscale⟩ := InheritedRows.exists_inherited_threshold
  have ht := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 by norm_num)).comp
    tendsto_natCast_atTop_atTop).const_mul (11 / 10 : ℝ)
  simp only [mul_zero] at ht
  filter_upwards [eventually_parent_window_bound, ht.eventually_lt_const hdelta, eventually_ge_atTop 1]
    with N hparent hsmall hN
  intro H hH hwindow
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hupper : H ≤ (11 / 10 : ℝ) / (N : ℝ) := by
    apply (le_div_iff₀ hNpos).mpr
    nlinarith [(hparent H hwindow).1]
  have hsmall' : (11 / 10 : ℝ) / (N : ℝ) < delta := by
    change (11 / 10 : ℝ) * (N : ℝ) ^ (-(1 : ℝ)) < delta at hsmall
    simpa only [Real.rpow_neg_one, div_eq_mul_inv] using hsmall
  exact hscale H hH (hupper.trans_lt hsmall')

structure Conditions (N : ℕ) : Prop where
  large : 16 ≤ N
  parent_window : ∀ H : ℝ, H ≤ Windows.windowFunction (11 / 10) N →
    (N : ℝ) * H ≤ (11 / 10 : ℝ) ∧ H ≤ 1
  parent_scale : ∀ H : ℝ, 0 < H → H ≤ Windows.windowFunction (11 / 10) N →
    InheritedRows.InheritedScale H
  inherited_creation : InheritedCreationBound N
  main_creation : MainCreationBound N
  new_scale : ∀ m : ℕ, 1 ≤ m → m ≤ N → ∀ H : ℝ, 0 < H →
    (N : ℝ) * H ≤ (3 / 4 : ℝ) →
    InheritedRows.InheritedScale H ∧ (Bins.retainedWindow m H).Nonempty ∧ N < Jobs.windowFirst H

theorem exists_threshold : ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Conditions N := by
  obtain ⟨scaleIndex, hscaleIndex, hscale⟩ := NewJobScale.eventually_new_job_scale
  have hinherited : ∀ᶠ N : ℕ in atTop, InheritedCreationBound N :=
    NewJobScale.eventually_inherited_new_jobs_creation_bound
  have hmain : ∀ᶠ N : ℕ in atTop, MainCreationBound N :=
    NewJobScale.eventually_main_new_jobs_creation_bound
  have hall : ∀ᶠ N : ℕ in atTop, Conditions N := by
    filter_upwards [eventually_ge_atTop 16, eventually_parent_window_bound, eventually_parent_scale, hinherited, hmain,
      eventually_ge_atTop scaleIndex] with N hN hparent hparentScale hi hm hs
    exact ⟨hN, hparent, hparentScale, hi, hm, fun m hm hmN H hH hcreated => hscale N hs m hm hmN H hH hcreated⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hall
  exact ⟨N₀, (hN₀ N₀ le_rfl).large, hN₀⟩

def threshold : ℕ := Classical.choose exists_threshold

theorem threshold_large : 16 ≤ threshold := (Classical.choose_spec exists_threshold).1

theorem threshold_conditions {N : ℕ} (hN : threshold ≤ N) : Conditions N :=
  (Classical.choose_spec exists_threshold).2 N hN

theorem inherited_newKeys_subset {m : ℕ} {state : Physical.State} (core : state.Core m)
    (parent : PieceId) (row : RowOperation.PrescribedRow) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) :
    (state.registry.activate parent).newGeometryKeys (state.inheritedGeometry parent row theta ht₀ ht₁) ⊆
      RowOperation.newJobs state.geometry state.registry.registered parent row
        (state.geometry.rectangles parent).x (state.geometry.rectangles parent).y
        (state.geometry.rectangles parent).longOrientation := by
  intro key hkey
  have hk := (Registry.mem_newGeometryKeys _ _ key).mp hkey
  have hafter := (RowOperation.startAndSplit_job_mem_iff state.geometry state.registry.registered parent row
    _ _ _ theta ht₀ ht₁ key hk.2.1).mp hk.1
  rcases hafter with hold | hnew
  · exact False.elim (hk.2.2 (((core.waiting key hk.2.1).1.mp hold.1).1))
  · exact hnew

theorem main_newKeys_subset {m : ℕ} {state : Physical.State} (core : state.Core m)
    (row : RowOperation.PrescribedRow) (hfit : row.H ≤ (state.geometry.rectangles .primary).longSide)
    (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) :
    state.registry.newGeometryKeys (state.mainGeometry row hfit theta ht₀ ht₁) ⊆
      MainRowOperation.newJobs state.geometry state.registry.registered row
        (state.geometry.rectangles .primary).longSide hfit
        (state.geometry.rectangles .primary).x (state.geometry.rectangles .primary).y
        (state.geometry.rectangles .primary).shortOrientation := by
  intro key hkey
  have hk := (Registry.mem_newGeometryKeys _ _ key).mp hkey
  have hafter := (MainRowOperation.startAndSplit_job_mem_iff state.geometry state.registry.registered row
    _ hfit _ _ _ theta ht₀ ht₁ key hk.2.1).mp hk.1
  rcases hafter with hold | hnew
  · exact False.elim (hk.2.2 (((core.waiting key hk.2.1).1.mp hold).1))
  · exact hnew

theorem inherited_height_window_bound {m : ℕ} {state : Physical.State} (core : state.Core m)
    (hN : 1 ≤ state.cursor) (parent : PieceId) (hjob : parent.IsJob)
    (hactive : parent ∈ state.geometry.active) (H : ℝ)
    (hheight : H = (state.geometry.rectangles parent).shortSide) :
    H ≤ Windows.windowFunction (11 / 10) state.cursor := by
  have hp := (core.waiting parent hjob).1.mp hactive
  have hd := ((core.waiting parent hjob).2 hactive).2
  have hb := JobRecord.waiting_height_bound (core.valid_records parent hp.1) hN
    (core.pending parent hp.1 hp.2)
  calc
    H = (state.registry.records parent).height := hheight.trans hd.symm
    _ ≤ _ := hb

theorem assigned_row_properties {m : ℕ} {state : Physical.State} (core : state.Core m)
    (parent : PieceId) (hjob : parent.IsJob) (hactive : parent ∈ state.geometry.active)
    (row : RowOperation.PrescribedRow)
    (hassigned : (state.registry.records parent).assignment = some (rowMembers row))
    (hheight : row.H = (state.geometry.rectangles parent).shortSide) :
    (∀ j < row.demand, state.cursor ≤ row.indices j) ∧
      (∀ j < row.demand, row.indices j ∈ Windows.admissible row.H) := by
  have hp := (core.waiting parent hjob).1.mp hactive
  have hd := ((core.waiting parent hjob).2 hactive).2
  have hfuture := (core.pending parent hp.1 hp.2).2
  rw [hassigned] at hfuture
  have hadmissible := JobRecord.assigned_admissible (core.valid_records parent hp.1) hassigned
  constructor
  · intro j hj
    exact hfuture _ ((mem_rowMembers row _).mpr ⟨⟨j, hj⟩, rfl⟩)
  · intro j hj
    have hi := hadmissible ((mem_rowMembers row _).mpr ⟨⟨j, hj⟩, rfl⟩)
    rwa [hd, ← hheight] at hi

theorem inherited_keys_ready {m : ℕ} {state : Physical.State} (core : state.Core m)
    (hm : 1 ≤ m) (hN : threshold ≤ state.cursor)
    (parent : PieceId) (row : RowOperation.PrescribedRow)
    (theta : ℝ) (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ))
    (hfuture : ∀ j < row.demand, state.cursor ≤ row.indices j)
    (hproduct : (state.cursor : ℝ) * row.H ≤ (11 / 10 : ℝ))
    (hendpoint : row.endpoint ≤ (1 + Geometry.eta) * row.H)
    (hgeometry : (state.inheritedGeometry parent row theta (by linarith) (by linarith)).JobGeometry) :
    ∀ key ∈ (state.registry.activate parent).newGeometryKeys
      (state.inheritedGeometry parent row theta (by linarith) (by linarith)),
      InheritedRows.InheritedScale ((state.inheritedGeometry parent row theta (by linarith) (by linarith)).rectangles key).shortSide ∧
      (Bins.retainedWindow m ((state.inheritedGeometry parent row theta (by linarith) (by linarith)).rectangles key).shortSide).Nonempty ∧
      state.cursor < Jobs.windowFirst ((state.inheritedGeometry parent row theta (by linarith) (by linarith)).rectangles key).shortSide := by
  intro key hkey
  have ready := threshold_conditions hN
  have hk := (Registry.mem_newGeometryKeys _ _ key).mp hkey
  have hnew := inherited_newKeys_subset core parent row theta (by linarith) (by linarith) hkey
  have hbound := ready.inherited_creation state.geometry state.registry.registered parent row _ _ _
    theta htLower htUpper hfuture hproduct hendpoint hgeometry key hnew
  exact ready.new_scale m hm core.cursor_lower _ (hgeometry.naturalJobs key hk.1 hk.2.1).1 hbound

theorem main_keys_ready {m : ℕ} {state : Physical.State} (core : state.Core m)
    (hm : 1 ≤ m) (hN : threshold ≤ state.cursor)
    (row : RowOperation.PrescribedRow) (hfit : row.H ≤ (state.geometry.rectangles .primary).longSide)
    (theta : ℝ) (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ))
    (hfuture : ∀ j < row.demand, state.cursor ≤ row.indices j)
    (hproduct : (state.cursor : ℝ) * row.H ≤ (11 / 10 : ℝ))
    (hendpoint : row.endpoint ≤ (1 + Geometry.eta) * row.H)
    (hgeometry : (state.mainGeometry row hfit theta (by linarith) (by linarith)).JobGeometry) :
    ∀ key ∈ state.registry.newGeometryKeys (state.mainGeometry row hfit theta (by linarith) (by linarith)),
      InheritedRows.InheritedScale ((state.mainGeometry row hfit theta (by linarith) (by linarith)).rectangles key).shortSide ∧
      (Bins.retainedWindow m ((state.mainGeometry row hfit theta (by linarith) (by linarith)).rectangles key).shortSide).Nonempty ∧
      state.cursor < Jobs.windowFirst ((state.mainGeometry row hfit theta (by linarith) (by linarith)).rectangles key).shortSide := by
  intro key hkey
  have ready := threshold_conditions hN
  have hk := (Registry.mem_newGeometryKeys _ _ key).mp hkey
  have hnew := main_newKeys_subset core row hfit theta (by linarith) (by linarith) hkey
  have hbound := ready.main_creation state.geometry state.registry.registered row _ hfit _ _ _
    theta htLower htUpper hfuture hproduct hendpoint hgeometry key hnew
  exact ready.new_scale m hm core.cursor_lower _ (hgeometry.naturalJobs key hk.1 hk.2.1).1 hbound

/-- The new-job scale and deadline inputs of commitInherited_core are now
conclusions of the actual operation. The assignment is the actual registry set. -/
theorem commitInherited_automatic {m : ℕ} {state : Physical.State} (core : state.Core m)
    (hm : 1 ≤ m) (hN : threshold ≤ state.cursor)
    (parent : PieceId) (hjob : parent.IsJob) (hactive : parent ∈ state.geometry.active)
    (row : RowPacking.ProcessedRow)
    (hassigned : (state.registry.records parent).assignment = some (rowMembers (.ofProcessed row)))
    (hwidth : row.W = (state.geometry.rectangles parent).longSide)
    (hheight : row.H = (state.geometry.rectangles parent).shortSide)
    (theta : ℝ) (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ)) :
    let after := state.commitInherited parent (.ofProcessed row) theta (by linarith) (by linarith)
    after.Core m ∧ ∀ key ∈ (state.registry.activate parent).newGeometryKeys after.geometry,
      InheritedRows.InheritedScale (after.geometry.rectangles key).shortSide ∧
      (Bins.retainedWindow m (after.geometry.rectangles key).shortSide).Nonempty ∧
      state.cursor < Jobs.windowFirst (after.geometry.rectangles key).shortSide := by
  have ready := threshold_conditions hN
  have hcursor : 1 ≤ state.cursor := by have := ready.large; omega
  have hHwindow := inherited_height_window_bound core hcursor parent hjob hactive row.H hheight
  have hparent := ready.parent_window row.H hHwindow
  have hprops := assigned_row_properties core parent hjob hactive (.ofProcessed row) hassigned hheight
  have hindices : ∀ j < row.demand, 16 ≤ row.indices j := fun j hj => ready.large.trans (hprops.1 j hj)
  have hreserve : (1 / 8 : ℝ) * row.H ^ (5 / 4 : ℝ) ≤ row.endpoint := by
    have h := row.endpoint_reserve
    linarith
  have hgeometry : (state.inheritedGeometry parent (.ofProcessed row) theta (by linarith) (by linarith)).JobGeometry :=
    RowOperation.startAndSplit_jobGeometry core.job_geometry state.registry.registered parent (.ofProcessed row)
      _ _ _ theta htLower htUpper hparent.2 hindices hprops.2 hreserve row.endpoint_small
  have hnew := inherited_keys_ready core hm hN parent (.ofProcessed row) theta htLower htUpper
    hprops.1 hparent.1 row.endpoint_small hgeometry
  refine ⟨?_, hnew⟩
  exact Physical.State.commitInherited_core core parent hjob hactive (.ofProcessed row) hassigned hwidth hheight
    theta htLower htUpper hparent.2 hindices hprops.2 hreserve row.endpoint_small
    (fun key hkey => (hnew key hkey).1) (fun key hkey => (hnew key hkey).2.2.le)

theorem marked_height_window_bound {N S : ℕ} {U : ℝ} (hN : 1 ≤ N) (hNS : N ≤ S)
    (hU : U ≤ (11 / 10 : ℝ)) :
    MainRows.markedHeight (S : ℝ) U ≤ Windows.windowFunction (11 / 10) N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hSpos : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by omega)
  have hmark : MainRows.markedHeight (S : ℝ) U ≤ Windows.windowFunction (11 / 10) S := by
    unfold MainRows.markedHeight Windows.windowFunction
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hU (Real.rpow_nonneg (Nat.cast_nonneg S) _))
  exact hmark.trans ((Windows.windowFunction_strictAntiOn (a := 11 / 10) (by norm_num)).antitoneOn
    hNpos hSpos (by exact_mod_cast hNS))

/-- Main rows are the literal greedy batches. Their marked height and actual
future members automatically imply every new job's scale and future deadline. -/
theorem commitMain_batch_automatic {m seed S : ℕ} {a U : ℝ} {state : Physical.State}
    (core : state.Core m) (hm : 1 ≤ m) (hN : threshold ≤ state.cursor)
    (hprimary : PieceId.primary ∈ state.geometry.active)
    (batch : MainRows.MainRowBatch {i | state.labels i = .main} seed S a
      (state.geometry.rectangles .primary).shortSide)
    (hUlower : 1 + MainRows.heightMargin (S : ℝ) ≤ U)
    (hUupper : U ≤ 11 / 10 - MainRows.heightMargin (S : ℝ))
    (hcursor : state.cursor ≤ S)
    (hfit : MainRows.markedHeight (S : ℝ) U ≤ (state.geometry.rectangles .primary).longSide)
    (hbefore : ∀ i ∈ state.mainReserved, i < state.cursor)
    (theta : ℝ) (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ)) :
    let row := batch.toPrescribedRow hUlower hUupper
    let after := state.commitMain row hfit theta (by linarith) (by linarith) (batch.indices batch.selection.count)
    after.Core m ∧ ∀ key ∈ state.registry.newGeometryKeys after.geometry,
      InheritedRows.InheritedScale (after.geometry.rectangles key).shortSide ∧
      (Bins.retainedWindow m (after.geometry.rectangles key).shortSide).Nonempty ∧
      state.cursor < Jobs.windowFirst (after.geometry.rectangles key).shortSide := by
  let row := batch.toPrescribedRow hUlower hUupper
  have ready := threshold_conditions hN
  have hNpos : 1 ≤ state.cursor := by have := ready.large; omega
  have hSpos : (0 : ℝ) < S := lt_of_lt_of_le (by norm_num) batch.scale.large
  have hmargin : 0 < MainRows.heightMargin (S : ℝ) := by unfold MainRows.heightMargin; positivity
  have hU : U ≤ (11 / 10 : ℝ) := by linarith
  have hHwindow := marked_height_window_bound hNpos hcursor hU
  have hparent := ready.parent_window row.H hHwindow
  have hmembers : ∀ j < row.demand, row.indices j ∈ batch.members := by
    intro j hj
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
  have hfuture : ∀ j < row.demand, state.cursor ≤ row.indices j :=
    fun j hj => hcursor.trans (batch.member_bounds (hmembers j hj)).1
  have hindices : ∀ j < row.demand, 16 ≤ row.indices j := fun j hj => ready.large.trans (hfuture j hj)
  have hmain : ∀ j < row.demand, state.labels (row.indices j) = .main :=
    fun j hj => (batch.member_bounds (hmembers j hj)).2.1
  have hadmissible : ∀ j < row.demand, row.indices j ∈ Windows.admissible row.H :=
    fun j hj => batch.marked_members_admissible hUlower hUupper _ (hmembers j hj)
  have he := batch.marked_endpoint_bounds hUlower hUupper
  have hreserve : (1 / 8 : ℝ) * row.H ^ (5 / 4 : ℝ) ≤ row.endpoint := he.1.le
  have hendpoint : row.endpoint ≤ (1 + Geometry.eta) * row.H := by
    have hH := row.height_pos
    norm_num [Geometry.eta]
    have hep : row.endpoint < row.H := he.2
    linarith
  have hgeometry : (state.mainGeometry row hfit theta (by linarith) (by linarith)).JobGeometry :=
    MainRowOperation.startAndSplit_jobGeometry core.job_geometry state.registry.registered row _ hfit
      _ _ _ theta htLower htUpper hparent.2 hindices hadmissible hreserve hendpoint
  have hnew := main_keys_ready core hm hN row hfit theta htLower htUpper hfuture hparent.1 hendpoint hgeometry
  refine ⟨?_, hnew⟩
  exact Physical.State.commitMain_core core hprimary row rfl hfit hbefore hfuture hmain theta htLower htUpper hparent.2
    hindices hadmissible hreserve hendpoint (fun key hkey => (hnew key hkey).1)
    (fun key hkey => (hnew key hkey).2.2.le) (batch.indices batch.selection.count)

theorem assigned_parent_conditions {m : ℕ} {state : Physical.State} (core : state.Core m)
    (hN : threshold ≤ state.cursor) (parent : PieceId) (hjob : parent.IsJob)
    (hactive : parent ∈ state.geometry.active) :
    InheritedRows.InheritedScale (state.registry.records parent).height ∧
      (state.registry.records parent).width ≤ 16 * (state.registry.records parent).height ^ (4 / 5 : ℝ) := by
  have ready := threshold_conditions hN
  have hp := (core.waiting parent hjob).1.mp hactive
  have hd := (core.waiting parent hjob).2 hactive
  have hNpos : 1 ≤ state.cursor := by have := ready.large; omega
  have hvalid := core.valid_records parent hp.1
  have hwindow := JobRecord.waiting_height_bound hvalid hNpos (core.pending parent hp.1 hp.2)
  refine ⟨ready.parent_scale _ hvalid.1 hwindow, ?_⟩
  rw [hd.1, hd.2]
  exact (core.job_geometry.naturalJobs parent hactive hjob).2

/-- Materialize precisely the registry's assigned set; the small-scale
condition for the parent is now obtained from the physical cursor as well. -/
def materializeAssignment {m : ℕ} {state : Physical.State} (core : state.Core m)
    (hN : threshold ≤ state.cursor) (parent : PieceId) (hjob : parent.IsJob)
    (hactive : parent ∈ state.geometry.active) (indices : Finset ℕ)
    (hassigned : (state.registry.records parent).assignment = some indices) : RowPacking.ProcessedRow :=
  let hp := (core.waiting parent hjob).1.mp hactive
  let conditions := assigned_parent_conditions core hN parent hjob hactive
  JobRecord.allocatedProcessedRow (core.valid_records parent hp.1) hassigned conditions.1 conditions.2

theorem materializeAssignment_spec {m : ℕ} {state : Physical.State} (core : state.Core m)
    (hN : threshold ≤ state.cursor) (parent : PieceId) (hjob : parent.IsJob)
    (hactive : parent ∈ state.geometry.active) (indices : Finset ℕ)
    (hassigned : (state.registry.records parent).assignment = some indices) :
    let row := materializeAssignment core hN parent hjob hactive indices hassigned
    row.W = (state.geometry.rectangles parent).longSide ∧
      row.H = (state.geometry.rectangles parent).shortSide ∧
      rowMembers (.ofProcessed row) = indices := by
  have hp := (core.waiting parent hjob).1.mp hactive
  have hd := (core.waiting parent hjob).2 hactive
  have conditions := assigned_parent_conditions core hN parent hjob hactive
  refine ⟨hd.1, hd.2, ?_⟩
  exact JobRecord.allocatedRow_members (core.valid_records parent hp.1) hassigned conditions.1 conditions.2

/-- This interface no longer accepts a preconstructed row or a parent/new
scale hypothesis: it uses the exact assigned finite set and actual dimensions. -/
theorem commitAllocated_automatic {m : ℕ} {state : Physical.State} (core : state.Core m)
    (hm : 1 ≤ m) (hN : threshold ≤ state.cursor)
    (parent : PieceId) (hjob : parent.IsJob) (hactive : parent ∈ state.geometry.active)
    (indices : Finset ℕ) (hassigned : (state.registry.records parent).assignment = some indices)
    (theta : ℝ) (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ)) :
    let row := materializeAssignment core hN parent hjob hactive indices hassigned
    let after := state.commitInherited parent (.ofProcessed row) theta (by linarith) (by linarith)
    after.Core m ∧ ∀ key ∈ (state.registry.activate parent).newGeometryKeys after.geometry,
      InheritedRows.InheritedScale (after.geometry.rectangles key).shortSide ∧
      (Bins.retainedWindow m (after.geometry.rectangles key).shortSide).Nonempty ∧
      state.cursor < Jobs.windowFirst (after.geometry.rectangles key).shortSide := by
  have hs := materializeAssignment_spec core hN parent hjob hactive indices hassigned
  exact commitInherited_automatic core hm hN parent hjob hactive _ (hs.2.2.symm ▸ hassigned)
    hs.1 hs.2.1 theta htLower htUpper

end

end TailPacking.AutomaticJobCreation
