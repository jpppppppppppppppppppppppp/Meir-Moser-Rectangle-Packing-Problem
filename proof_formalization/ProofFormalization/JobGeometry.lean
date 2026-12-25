import ProofFormalization.InheritedRows

/-!
# Actual state invariants for principal and endpoint jobs

These predicates concern the dimensions of the rectangles stored in the
real global partition. Their preservation is proved for the actual update
functions. Waiting-time and allocation claims are deliberately separate.
-/

namespace TailPacking.PackingState

open Set

noncomputable section

namespace Rectangle

def shortSide (r : Rectangle) : ℝ := min r.width r.height
def longSide (r : Rectangle) : ℝ := max r.width r.height

def NaturalJob (r : Rectangle) : Prop :=
  0 < r.shortSide ∧ r.longSide ≤ 16 * r.shortSide ^ (4 / 5 : ℝ)

def PrincipalProfile (r : Rectangle) (n : ℕ) : Prop :=
  16 ≤ n ∧ r.longSide = 1 / (n : ℝ) ∧
    (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤ r.shortSide ∧
      r.shortSide ≤ (11 / 10 : ℝ) * (n : ℝ) ^ (-(5 / 4 : ℝ))

theorem shortSide_map (r : Rectangle) (x y : ℝ) (swapped : Bool) :
    (r.map x y swapped).shortSide = r.shortSide := by
  cases swapped <;> simp [shortSide, map, min_comm]

theorem longSide_map (r : Rectangle) (x y : ℝ) (swapped : Bool) :
    (r.map x y swapped).longSide = r.longSide := by
  cases swapped <;> simp [longSide, map, max_comm]

theorem naturalJob_map (r : Rectangle) (x y : ℝ) (swapped : Bool) :
    (r.map x y swapped).NaturalJob ↔ r.NaturalJob := by
  simp only [NaturalJob, shortSide_map, longSide_map]

theorem principalProfile_map (r : Rectangle) (x y : ℝ) (swapped : Bool) (n : ℕ) :
    (r.map x y swapped).PrincipalProfile n ↔ r.PrincipalProfile n := by
  simp only [PrincipalProfile, shortSide_map, longSide_map]

theorem naturalJob_of_short_height (r : Rectangle) (hpos : 0 < r.height)
    (horder : r.height ≤ r.width) (hwidth : r.width ≤ 16 * r.height ^ (4 / 5 : ℝ)) : r.NaturalJob := by
  simpa only [NaturalJob, shortSide, longSide, min_eq_right horder, max_eq_left horder] using ⟨hpos, hwidth⟩

theorem naturalJob_of_short_width (r : Rectangle) (hpos : 0 < r.width)
    (horder : r.width ≤ r.height) (hheight : r.height ≤ 16 * r.width ^ (4 / 5 : ℝ)) : r.NaturalJob := by
  simpa only [NaturalJob, shortSide, longSide, min_eq_left horder, max_eq_right horder] using ⟨hpos, hheight⟩

theorem principalProfile_of_width (r : Rectangle) {n : ℕ} (hn : 16 ≤ n)
    (hwidth : r.width = 1 / (n : ℝ))
    (hlower : (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤ r.height)
    (hupper : r.height ≤ (11 / 10 : ℝ) * (n : ℝ) ^ (-(5 / 4 : ℝ))) : r.PrincipalProfile n := by
  have hshort := RowPacking.principal_gap_shorter_than_width hn hupper
  have horder : r.height ≤ r.width := by rw [hwidth]; exact hshort.le
  simp only [PrincipalProfile, shortSide, longSide, min_eq_right horder, max_eq_left horder]
  exact ⟨hn, hwidth, hlower, hupper⟩

theorem PrincipalProfile.naturalJob {r : Rectangle} {n : ℕ} (h : r.PrincipalProfile n) : r.NaturalJob := by
  have hclosure := RowPacking.principal_natural_width_closure h.1 h.2.2.1 h.2.2.2
  exact ⟨hclosure.1, h.2.1 ▸ hclosure.2.2⟩

theorem PrincipalProfile.area {r : Rectangle} {n : ℕ} (h : r.PrincipalProfile n) :
    r.area = (1 / (n : ℝ)) * r.shortSide := by
  rw [← h.2.1]
  exact (max_mul_min r.width r.height).symm

/-- Even the terminal rectangle before its immediate split has the natural
width bound. The stronger reserve remains available from the originating row. -/
theorem naturalJob_of_terminal (r : Rectangle) (hH : 0 < r.height) (hsmall : r.height ≤ 1)
    (hreserve : (1 / 8 : ℝ) * r.height ^ (5 / 4 : ℝ) ≤ r.width)
    (hupper : r.width ≤ (1 + Geometry.eta) * r.height) : r.NaturalJob := by
  have hpow := Real.rpow_pos_of_pos hH (5 / 4 : ℝ)
  have he : 0 < r.width := by linarith
  by_cases horder : r.width ≤ r.height
  · apply naturalJob_of_short_width r he horder
    apply RowPacking.natural_width_from_reserve hH.le he.le
    linarith
  · have horder' : r.height ≤ r.width := le_of_not_ge horder
    apply naturalJob_of_short_height r hH horder'
    have hp := Real.self_le_rpow_of_le_one hH.le hsmall (by norm_num : (4 / 5 : ℝ) ≤ 1)
    dsimp [Geometry.eta] at hupper
    linarith

end Rectangle

namespace PieceId

def IsJob : PieceId → Prop
  | .principal _ => True
  | .endpoint _ => True
  | _ => False

def JobCertificate (key : PieceId) (r : Rectangle) : Prop :=
  match key with
  | .principal n => r.PrincipalProfile n
  | .endpoint _ => r.NaturalJob
  | _ => True

theorem jobCertificate_map (key : PieceId) (r : Rectangle) (x y : ℝ) (swapped : Bool) :
    key.JobCertificate (r.map x y swapped) ↔ key.JobCertificate r := by
  cases key <;> simp only [JobCertificate, Rectangle.principalProfile_map, Rectangle.naturalJob_map]

theorem JobCertificate.naturalJob {key : PieceId} {r : Rectangle}
    (h : key.JobCertificate r) (hjob : key.IsJob) : r.NaturalJob := by
  cases key with
  | primary => cases hjob
  | tile n => cases hjob
  | principal n => exact Rectangle.PrincipalProfile.naturalJob h
  | endpoint n => exact h

end PieceId

namespace State

def JobGeometry (state : State) : Prop :=
  ∀ key ∈ state.active, key.JobCertificate (state.rectangles key)

def NaturalJobs (state : State) : Prop :=
  ∀ key ∈ state.active, key.IsJob → (state.rectangles key).NaturalJob

def PrincipalProfiles (state : State) : Prop :=
  ∀ n, PieceId.principal n ∈ state.active → (state.rectangles (.principal n)).PrincipalProfile n

theorem JobGeometry.naturalJobs {state : State} (h : state.JobGeometry) : state.NaturalJobs :=
  fun key hkey hjob => (h key hkey).naturalJob hjob

theorem JobGeometry.principalProfiles {state : State} (h : state.JobGeometry) : state.PrincipalProfiles :=
  fun n hn => h (.principal n) hn

theorem initial_jobGeometry (side : ℝ) (hs : 0 ≤ side) : (initial side hs).JobGeometry := by
  intro key hkey
  have heq : key = .primary := by simpa only [initial, Finset.mem_singleton] using hkey
  subst key
  trivial

/-- All unchanged jobs keep their genuine stored dimensions; every new job
receives its proved local certificate. This is an invariant of the actual
refinement function, rather than an abstract transition relation. -/
theorem refineFamily_jobGeometry {ι : Type*} [Fintype ι] {state : State}
    (h : state.JobGeometry) (parent : PieceId) (labels : ι → PieceId) (rectangles : ι → Rectangle)
    (hinj : Function.Injective labels)
    (hnew : ∀ i, (labels i).JobCertificate (rectangles i)) :
    (state.refineFamily parent labels rectangles).JobGeometry := by
  classical
  intro key hkey
  change key ∈ state.active.erase parent ∪ Finset.univ.image labels at hkey
  by_cases hchild : key ∈ Finset.univ.image labels
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hchild
    have hmem : labels i ∈ Finset.univ.image labels := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    change (labels i).JobCertificate (if labels i ∈ Finset.univ.image labels then
      familyRectangles state labels rectangles (labels i) else state.rectangles (labels i))
    rw [if_pos hmem, familyRectangles_at state labels rectangles hinj i]
    exact hnew i
  · have hold : key ∈ state.active := Finset.mem_of_mem_erase ((Finset.mem_union.mp hkey).resolve_right hchild)
    change key.JobCertificate (if key ∈ Finset.univ.image labels then familyRectangles state labels rectangles key
      else state.rectangles key)
    rw [if_neg hchild]
    exact h key hold

end State

namespace RowOperation

theorem local_jobCertificate (row : PrescribedRow) (endpointId : ℕ)
    (hsmall : row.H ≤ 1)
    (hindices : ∀ j < row.demand, 16 ≤ row.indices j)
    (hadmissible : ∀ j < row.demand, row.indices j ∈ Windows.admissible row.H)
    (hreserve : (1 / 8 : ℝ) * row.H ^ (5 / 4 : ℝ) ≤ row.endpoint)
    (hendpoint : row.endpoint ≤ (1 + Geometry.eta) * row.H) :
    ∀ tag, (labels row endpointId tag).JobCertificate (localRectangle row tag) := by
  intro tag
  cases tag with
  | inl tag =>
      rcases tag with ⟨j, bit⟩
      cases bit with
      | true => trivial
      | false =>
          apply Rectangle.principalProfile_of_width _ (hindices j j.isLt) rfl
          · have h := ((Windows.admissible_iff_profile _ _).mp (hadmissible j j.isLt)).2.1
            simpa only [localRectangle, tileHeight, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one] using h
          · have h := ((Windows.admissible_iff_profile _ _).mp (hadmissible j j.isLt)).2.2
            simpa only [localRectangle, tileHeight, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one] using h
  | inr tag =>
      exact Rectangle.naturalJob_of_terminal _ row.height_pos hsmall hreserve hendpoint

theorem start_jobGeometry {state : State} (h : state.JobGeometry) (parent : PieceId)
    (row : PrescribedRow) (x y : ℝ) (swapped : Bool) (endpointId : ℕ)
    (hsmall : row.H ≤ 1)
    (hindices : ∀ j < row.demand, 16 ≤ row.indices j)
    (hadmissible : ∀ j < row.demand, row.indices j ∈ Windows.admissible row.H)
    (hreserve : (1 / 8 : ℝ) * row.H ^ (5 / 4 : ℝ) ≤ row.endpoint)
    (hendpoint : row.endpoint ≤ (1 + Geometry.eta) * row.H) :
    (start state parent row x y swapped endpointId).JobGeometry := by
  apply State.refineFamily_jobGeometry h parent _ _ (labels_injective row endpointId)
  intro tag
  apply (PieceId.jobCertificate_map _ _ x y swapped).mpr
  exact local_jobCertificate row endpointId hsmall hindices hadmissible hreserve hendpoint tag

end RowOperation

namespace MainRowOperation

theorem start_jobGeometry {state : State} (h : state.JobGeometry)
    (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (endpointId : ℕ)
    (hsmall : row.H ≤ 1)
    (hindices : ∀ j < row.demand, 16 ≤ row.indices j)
    (hadmissible : ∀ j < row.demand, row.indices j ∈ Windows.admissible row.H)
    (hreserve : (1 / 8 : ℝ) * row.H ^ (5 / 4 : ℝ) ≤ row.endpoint)
    (hendpoint : row.endpoint ≤ (1 + Geometry.eta) * row.H) :
    (start state row longSide hfit x y swapped endpointId).JobGeometry := by
  apply State.refineFamily_jobGeometry h .primary _ _ (labels_injective row endpointId)
  intro tag
  apply (PieceId.jobCertificate_map _ _ x y swapped).mpr
  cases tag with
  | inl tag => exact RowOperation.local_jobCertificate row endpointId hsmall hindices hadmissible hreserve hendpoint tag
  | inr tag => trivial

end MainRowOperation

namespace EndpointOperation

theorem split_jobGeometry {state : State} (h : state.JobGeometry) (parent : PieceId)
    (H e theta : ℝ) (hH : 0 < H) (he : 0 ≤ e)
    (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ))
    (hreserve : (1 / 8 : ℝ) * H ^ (5 / 4 : ℝ) ≤ e)
    (hendpoint : e ≤ (1 + Geometry.eta) * H)
    (x y : ℝ) (swapped : Bool) (leftId rightId : ℕ) (hne : leftId ≠ rightId) :
    (split state parent H e theta hH.le he (by linarith) (by linarith)
      x y swapped leftId rightId).JobGeometry := by
  apply State.refineFamily_jobGeometry h parent _ _ (labels_injective hne)
  intro tag
  apply (PieceId.jobCertificate_map _ _ x y swapped).mpr
  have hc := RowPacking.endpoint_natural_width_closure hH hreserve hendpoint htLower htUpper
  cases tag with
  | false =>
      apply Rectangle.naturalJob_of_short_width _ hc.1.1 (by dsimp [localRectangle]; linarith [hc.1.2.1]) hc.1.2.2
  | true =>
      apply Rectangle.naturalJob_of_short_width _ hc.2.1 (by dsimp [localRectangle]; linarith [hc.2.2.1]) hc.2.2.2

end EndpointOperation


/-- The inherited-row construction supplies every local geometric premise
needed by the actual global row update. Only its original admissible distinct
allocation and the old invariant remain as inputs. -/
theorem inherited_start_jobGeometry {state : State} (h : state.JobGeometry) (parent : PieceId)
    {W H : ℝ} (hH : 0 < H) (hW : H ≤ W) (hscale : InheritedRows.InheritedScale H)
    (hnatural : W ≤ 16 * H ^ (4 / 5 : ℝ))
    (indices : ℕ → ℕ) (hadmissible : ∀ j < InheritedRows.inheritedDemand W H, indices j ∈ Windows.admissible H)
    (hdistinct : Set.InjOn indices (Set.Iio (InheritedRows.inheritedDemand W H)))
    (x y : ℝ) (swapped : Bool) (endpointId : ℕ) :
    (RowOperation.start state parent
      (RowOperation.PrescribedRow.ofProcessed
        (InheritedRows.materializeInheritedRow hH hW hscale hnatural indices hadmissible hdistinct))
      x y swapped endpointId).JobGeometry := by
  let processed := InheritedRows.materializeInheritedRow hH hW hscale hnatural indices hadmissible hdistinct
  let row := RowOperation.PrescribedRow.ofProcessed processed
  apply RowOperation.start_jobGeometry h parent row x y swapped endpointId
  · change H ≤ 1
    linarith [hscale.window]
  · intro j hj
    exact InheritedRows.admissible_index_large hscale (hadmissible j hj)
  · exact hadmissible
  · exact processed.endpoint_reserve
  · exact processed.endpoint_small

/-- A main batch fixed before its height mark supplies all principal and
endpoint job certificates for the actual full-strip update. -/
theorem main_batch_start_jobGeometry {state : State} (h : state.JobGeometry)
    {main : Set ℕ} {m S : ℕ} {a W U : ℝ} (batch : MainRows.MainRowBatch main m S a W)
    (hUlower : 1 + MainRows.heightMargin (S : ℝ) ≤ U)
    (hUupper : U ≤ 11 / 10 - MainRows.heightMargin (S : ℝ))
    (longSide : ℝ) (hfit : MainRows.markedHeight (S : ℝ) U ≤ longSide)
    (x y : ℝ) (swapped : Bool) (endpointId : ℕ) :
    (MainRowOperation.start state (batch.toPrescribedRow hUlower hUupper)
      longSide hfit x y swapped endpointId).JobGeometry := by
  have hH := MainRows.marked_height_bounds batch.height_scale hUlower hUupper
  have he := batch.marked_endpoint_bounds hUlower hUupper
  have hroot : 1 ≤ Real.sqrt (S : ℝ) := by simpa using Real.sqrt_le_sqrt batch.scale.large
  have hpower := MainRows.bin_power_le_self batch.scale.large
  have hS16 : (16 : ℝ) ≤ S := by linarith [batch.scale.candidates]
  have hS0 : (0 : ℝ) < S := by linarith
  apply MainRowOperation.start_jobGeometry h _ longSide hfit x y swapped endpointId
  · change MainRows.markedHeight (S : ℝ) U ≤ 1
    exact hH.2.trans ((div_le_iff₀ hS0).mpr (by linarith))
  · intro j hj
    have hjmem : batch.indices j ∈ batch.members := Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    have hjS := (batch.member_bounds hjmem).1
    exact le_trans (by exact_mod_cast hS16) hjS
  · intro j hj
    exact batch.marked_members_admissible hUlower hUupper _
      (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)
  · exact he.1.le
  · change (batch.toPrescribedRow hUlower hUupper).endpoint ≤ (1 + Geometry.eta) * MainRows.markedHeight (S : ℝ) U
    dsimp [Geometry.eta]
    linarith [he.2]

namespace State

theorem JobGeometry.principal_area_formula {state : State} (h : state.JobGeometry) {n : ℕ}
    (hn : PieceId.principal n ∈ state.active) :
    (state.rectangles (.principal n)).area = (1 / (n : ℝ)) * (state.rectangles (.principal n)).shortSide :=
  (h.principalProfiles n hn).area

theorem JobGeometry.principal_source_positive {state : State} (h : state.JobGeometry) {n : ℕ}
    (hn : PieceId.principal n ∈ state.active) : 1 ≤ n := by
  have hlarge := (h.principalProfiles n hn).1
  omega

theorem JobGeometry.principal_gap_profile {state : State} (h : state.JobGeometry) {n : ℕ}
    (hn : PieceId.principal n ∈ state.active) :
    (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤ (state.rectangles (.principal n)).shortSide ∧
      (state.rectangles (.principal n)).shortSide ≤ (11 / 10 : ℝ) * (n : ℝ) ^ (-(5 / 4 : ℝ)) :=
  (h.principalProfiles n hn).2.2

end State

end

end TailPacking.PackingState
