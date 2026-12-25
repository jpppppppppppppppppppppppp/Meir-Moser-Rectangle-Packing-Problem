import ProofFormalization.RowPacking

/-!
# Finite global geometric states and certified refinement

The state stores actual closed rectangles in the common plane. Validity is
geometric coverage, disjoint interiors and correct shapes for tile labels.
An area-sum identity is not a validity field: it is derived from these facts.
-/

namespace TailPacking.PackingState

open Set MeasureTheory

noncomputable section

structure Rectangle where
  x : ℝ
  y : ℝ
  width : ℝ
  height : ℝ
  width_nonnegative : 0 ≤ width
  height_nonnegative : 0 ≤ height

namespace Rectangle

def region (r : Rectangle) : Set (ℝ × ℝ) := RowPacking.box r.x r.y r.width r.height

def area (r : Rectangle) : ℝ := r.width * r.height

theorem area_nonnegative (r : Rectangle) : 0 ≤ r.area :=
  mul_nonneg r.width_nonnegative r.height_nonnegative

theorem measurable (r : Rectangle) : MeasurableSet r.region :=
  measurableSet_Icc.prod measurableSet_Icc

theorem volume_region (r : Rectangle) : volume r.region = ENNReal.ofReal r.area :=
  RowPacking.volume_box _ _ _ _ r.width_nonnegative

theorem volume_interior (r : Rectangle) : volume (interior r.region) = ENNReal.ofReal r.area := by
  rw [region, RowPacking.interior_box, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo, Real.volume_Ioo, add_sub_cancel_left, add_sub_cancel_left,
    ← ENNReal.ofReal_mul r.width_nonnegative]
  rfl

theorem region_ae_eq_interior (r : Rectangle) : r.region =ᵐ[volume] interior r.region := by
  have hdiff : volume (r.region \ interior r.region) = 0 := by
    rw [measure_diff interior_subset isOpen_interior.measurableSet.nullMeasurableSet
      (by rw [volume_interior]; exact ENNReal.ofReal_ne_top), volume_region, volume_interior, tsub_self]
  rw [ae_eq_set]
  exact ⟨hdiff, by simp [diff_eq_empty.mpr interior_subset]⟩

theorem aedisjoint_of_disjoint_interiors (r s : Rectangle)
    (h : Disjoint (interior r.region) (interior s.region)) : AEDisjoint volume r.region s.region :=
  h.aedisjoint.congr r.region_ae_eq_interior s.region_ae_eq_interior

end Rectangle

inductive PieceId where
  | primary
  | tile (index : ℕ)
  | principal (source : ℕ)
  | endpoint (identifier : ℕ)
  deriving DecidableEq

structure State where
  active : Finset PieceId
  rectangles : PieceId → Rectangle

namespace State

def covered (state : State) : Set (ℝ × ℝ) := ⋃ i ∈ state.active, (state.rectangles i).region

def Valid (side : ℝ) (state : State) : Prop :=
  state.covered = squareSet side ∧
  (∀ i ∈ state.active, ∀ j ∈ state.active, i ≠ j →
    Disjoint (interior (state.rectangles i).region) (interior (state.rectangles j).region)) ∧
  ∀ n, PieceId.tile n ∈ state.active →
    ∃ p : Placement, (state.rectangles (.tile n)).region = rectangleSet n p

def initial (side : ℝ) (hs : 0 ≤ side) : State :=
  ⟨{.primary}, fun _ => ⟨0, 0, side, side, hs, hs⟩⟩

theorem initial_valid (side : ℝ) (hs : 0 ≤ side) : (initial side hs).Valid side := by
  constructor
  · simp [covered, initial, Rectangle.region, RowPacking.box, squareSet]
  constructor
  · intro i hi j hj hij
    simp only [initial, Finset.mem_singleton] at hi hj
    exact False.elim (hij (hi.trans hj.symm))
  · intro n hn
    simp [initial] at hn

theorem region_subset_square {side : ℝ} {state : State} (h : state.Valid side)
    {i : PieceId} (hi : i ∈ state.active) : (state.rectangles i).region ⊆ squareSet side := by
  rw [← h.1]
  exact subset_iUnion_of_subset i (subset_iUnion_of_subset hi Subset.rfl)

/-- A finite partition's area identity follows from geometric coverage and
interior disjointness, with rectangle boundaries proved null separately. -/
theorem area_sum {side : ℝ} (hs : 0 ≤ side) {state : State} (h : state.Valid side) :
    (∑ i ∈ state.active, (state.rectangles i).area) = side ^ 2 := by
  have hd : (↑state.active : Set PieceId).Pairwise
      (fun i j => AEDisjoint volume (state.rectangles i).region (state.rectangles j).region) := by
    intro i hi j hj hij
    exact Rectangle.aedisjoint_of_disjoint_interiors _ _ (h.2.1 i hi j hj hij)
  have hm : ∀ i ∈ state.active, NullMeasurableSet (state.rectangles i).region volume :=
    fun i _ => (state.rectangles i).measurable.nullMeasurableSet
  have hsum := measure_biUnion_finset₀ hd hm
  change volume state.covered = ∑ i ∈ state.active, volume (state.rectangles i).region at hsum
  rw [h.1, volume_squareSet side hs] at hsum
  simp_rw [Rectangle.volume_region] at hsum
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (state.rectangles i).area_nonnegative)] at hsum
  have hreal := congrArg ENNReal.toReal hsum.symm
  simpa only [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _ => (state.rectangles i).area_nonnegative)),
    ENNReal.toReal_ofReal (sq_nonneg side)] using hreal

/-- Geometry alone supplies coordinates for every active original tile. -/
theorem active_tile_placements {side : ℝ} {state : State} (h : state.Valid side) :
    ∃ f : ℕ → Placement,
      (∀ n, PieceId.tile n ∈ state.active → Fits side n (f n)) ∧
      ∀ i, 0 < i → PieceId.tile i ∈ state.active →
        ∀ j, 0 < j → PieceId.tile j ∈ state.active → i ≠ j → Separated i j (f i) (f j) := by
  classical
  let f : ℕ → Placement := fun n =>
    if hn : PieceId.tile n ∈ state.active then (h.2.2 n hn).choose else (0, 0, false)
  have hf : ∀ n, ∀ hn : PieceId.tile n ∈ state.active,
      (state.rectangles (.tile n)).region = rectangleSet n (f n) := by
    intro n hn
    simp only [f, dif_pos hn]
    exact (h.2.2 n hn).choose_spec
  refine ⟨f, ?_, ?_⟩
  · intro n hn
    apply (fits_iff_rectangle_subset side n (f n)).mpr
    rw [← hf n hn]
    exact region_subset_square h hn
  · intro i hi him j hj hjm hij
    apply (separated_iff_disjoint_interiors i j hi hj (f i) (f j)).mpr
    rw [← hf i him, ← hf j hjm]
    exact h.2.1 _ him _ hjm (by intro heq; cases heq; exact hij rfl)

theorem placed_prefix_is_finitePacking {side : ℝ} {state : State} (h : state.Valid side)
    (m L : ℕ) (hm : 1 ≤ m)
    (hplaced : ∀ n, m ≤ n → n ≤ L → PieceId.tile n ∈ state.active) :
    ∃ f : ℕ → Placement, FinitePacking m L side f := by
  obtain ⟨f, hfits, hsep⟩ := active_tile_placements h
  exact ⟨f, ⟨fun n hn hnL => hfits n (hplaced n hn hnL),
    fun i hi hiL j hj hjL hij => hsep i (by omega) (hplaced i hi hiL)
      j (by omega) (hplaced j hj hjL) hij⟩⟩

/-- Replace one active region by a finite family of new actual rectangles.
The parent label may be reused, as it is for the smaller primary rectangle. -/
def refine (state : State) (parent : PieceId) (children : Finset PieceId)
    (rectangles : PieceId → Rectangle) : State :=
  ⟨state.active.erase parent ∪ children,
    fun i => if i ∈ children then rectangles i else state.rectangles i⟩

theorem refine_child_region (state : State) (parent : PieceId) (children : Finset PieceId)
    (rectangles : PieceId → Rectangle) {i : PieceId} (hi : i ∈ children) :
    ((state.refine parent children rectangles).rectangles i).region = (rectangles i).region := by
  simp [refine, hi]

theorem refine_old_region (state : State) (parent : PieceId) (children : Finset PieceId)
    (rectangles : PieceId → Rectangle) {i : PieceId} (hi : i ∉ children) :
    ((state.refine parent children rectangles).rectangles i).region = (state.rectangles i).region := by
  simp [refine, hi]

theorem refine_valid {side : ℝ} {state : State} (h : state.Valid side)
    (parent : PieceId) (hparent : parent ∈ state.active)
    (children : Finset PieceId) (rectangles : PieceId → Rectangle)
    (hfresh : ∀ i ∈ children, i ∉ state.active.erase parent)
    (hcover : (⋃ i ∈ children, (rectangles i).region) = (state.rectangles parent).region)
    (hdisjoint : ∀ i ∈ children, ∀ j ∈ children, i ≠ j →
      Disjoint (interior (rectangles i).region) (interior (rectangles j).region))
    (htiles : ∀ n, PieceId.tile n ∈ children →
      ∃ p : Placement, (rectangles (.tile n)).region = rectangleSet n p) :
    (state.refine parent children rectangles).Valid side := by
  have hchildSubset : ∀ i ∈ children, (rectangles i).region ⊆ (state.rectangles parent).region := by
    intro i hi
    rw [← hcover]
    exact subset_iUnion_of_subset i (subset_iUnion_of_subset hi Subset.rfl)
  have holdNotChild : ∀ i ∈ state.active.erase parent, i ∉ children := by
    intro i hi hc
    exact hfresh i hc hi
  constructor
  · rw [← h.1]
    ext z
    simp only [covered, mem_iUnion]
    constructor
    · rintro ⟨i, hi, hz⟩
      rcases Finset.mem_union.mp hi with hold | hnew
      · rw [refine_old_region _ _ _ _ (holdNotChild i hold)] at hz
        exact ⟨i, Finset.mem_of_mem_erase hold, hz⟩
      · rw [refine_child_region _ _ _ _ hnew] at hz
        exact ⟨parent, hparent, hchildSubset i hnew hz⟩
    · rintro ⟨i, hi, hz⟩
      by_cases hip : i = parent
      · subst i
        rw [← hcover] at hz
        obtain ⟨j, hj, hzj⟩ := mem_iUnion.mp hz |>.imp fun j => mem_iUnion.mp
        refine ⟨j, Finset.mem_union_right _ hj, ?_⟩
        rw [refine_child_region _ _ _ _ hj]
        exact hzj
      · have hold : i ∈ state.active.erase parent := Finset.mem_erase.mpr ⟨hip, hi⟩
        refine ⟨i, Finset.mem_union_left _ hold, ?_⟩
        rw [refine_old_region _ _ _ _ (holdNotChild i hold)]
        exact hz
  constructor
  · intro i hi j hj hij
    rcases Finset.mem_union.mp hi with hiOld | hiNew <;>
      rcases Finset.mem_union.mp hj with hjOld | hjNew
    · rw [refine_old_region _ _ _ _ (holdNotChild i hiOld),
        refine_old_region _ _ _ _ (holdNotChild j hjOld)]
      exact h.2.1 i (Finset.mem_of_mem_erase hiOld) j (Finset.mem_of_mem_erase hjOld) hij
    · rw [refine_old_region _ _ _ _ (holdNotChild i hiOld), refine_child_region _ _ _ _ hjNew]
      exact (h.2.1 i (Finset.mem_of_mem_erase hiOld) parent hparent (Finset.mem_erase.mp hiOld).1).mono_right
        (interior_mono (hchildSubset j hjNew))
    · rw [refine_child_region _ _ _ _ hiNew, refine_old_region _ _ _ _ (holdNotChild j hjOld)]
      exact (h.2.1 parent hparent j (Finset.mem_of_mem_erase hjOld)
        (Finset.mem_erase.mp hjOld).1.symm).mono_left (interior_mono (hchildSubset i hiNew))
    · rw [refine_child_region _ _ _ _ hiNew, refine_child_region _ _ _ _ hjNew]
      exact hdisjoint i hiNew j hjNew hij
  · intro n hn
    by_cases hnew : PieceId.tile n ∈ children
    · rw [refine_child_region _ _ _ _ hnew]
      exact htiles n hnew
    · rw [refine_old_region _ _ _ _ hnew]
      have hold := (Finset.mem_union.mp hn).resolve_right hnew
      exact h.2.2 n (Finset.mem_of_mem_erase hold)

inductive Category where
  | primary
  | placed
  | reserved
  | principal
  | endpoint
  deriving DecidableEq

/-- A tile's geometric position is created when its row starts. It becomes
formally placed when the physical cursor passes its original index. -/
def categoryAt (N : ℕ) : PieceId → Category
  | .primary => .primary
  | .tile n => if n < N then .placed else .reserved
  | .principal _ => .principal
  | .endpoint _ => .endpoint

def areaBy (state : State) (N : ℕ) (category : Category) : ℝ :=
  ∑ i ∈ state.active, if categoryAt N i = category then (state.rectangles i).area else 0

theorem areaBy_nonnegative (state : State) (N : ℕ) (category : Category) :
    0 ≤ state.areaBy N category := by
  apply Finset.sum_nonneg
  intro i hi
  split
  · exact (state.rectangles i).area_nonnegative
  · exact le_rfl

/-- This five-way ledger is derived by classifying the actual partition
pieces. None of its category-area sums is a field assumed by validity. -/
theorem five_category_area_sum {side : ℝ} (hs : 0 ≤ side) {state : State}
    (h : state.Valid side) (N : ℕ) :
    state.areaBy N .primary + state.areaBy N .principal + state.areaBy N .endpoint +
      state.areaBy N .reserved + state.areaBy N .placed = side ^ 2 := by
  have hsplit :
      (∑ i ∈ state.active,
        ((if categoryAt N i = .primary then (state.rectangles i).area else 0) +
        (if categoryAt N i = .principal then (state.rectangles i).area else 0) +
        (if categoryAt N i = .endpoint then (state.rectangles i).area else 0) +
        (if categoryAt N i = .reserved then (state.rectangles i).area else 0) +
        (if categoryAt N i = .placed then (state.rectangles i).area else 0))) =
        ∑ i ∈ state.active, (state.rectangles i).area := by
    apply Finset.sum_congr rfl
    intro i hi
    cases i with
    | primary => simp [categoryAt]
    | principal n => simp [categoryAt]
    | endpoint n => simp [categoryAt]
    | tile n => by_cases hn : n < N <;> simp [categoryAt, hn]
  simp only [Finset.sum_add_distrib] at hsplit
  exact hsplit.trans (area_sum hs h)

theorem tile_area_eq {side : ℝ} {state : State} (h : state.Valid side)
    {n : ℕ} (hn : PieceId.tile n ∈ state.active) : (state.rectangles (.tile n)).area = tileArea n := by
  obtain ⟨p, hp⟩ := h.2.2 n hn
  have hvolume := congrArg volume hp
  rw [Rectangle.volume_region, volume_rectangleSet] at hvolume
  have hreal := congrArg ENNReal.toReal hvolume
  simpa only [ENNReal.toReal_ofReal (state.rectangles (.tile n)).area_nonnegative,
    ENNReal.toReal_ofReal (tileArea_nonneg n)] using hreal

def HasPlacedPrefix (state : State) (m N : ℕ) : Prop :=
  ∀ n, m ≤ n → n < N → PieceId.tile n ∈ state.active

def NoEarlierTiles (state : State) (m : ℕ) : Prop :=
  ∀ n, PieceId.tile n ∈ state.active → m ≤ n

theorem placed_area_eq_prefix_sum {side : ℝ} {state : State} (h : state.Valid side)
    (m N : ℕ) (hprefix : state.HasPlacedPrefix m N) (hearly : state.NoEarlierTiles m) :
    state.areaBy N .placed = ∑ n ∈ Finset.Ico m N, tileArea n := by
  have hfilter : state.active.filter (fun i => categoryAt N i = .placed) =
      (Finset.Ico m N).image PieceId.tile := by
    ext i
    cases i with
    | primary => simp [categoryAt]
    | principal n => simp [categoryAt]
    | endpoint n => simp [categoryAt]
    | tile n =>
        simp only [Finset.mem_filter, categoryAt, Finset.mem_image]
        constructor
        · rintro ⟨hn, hcat⟩
          have hnN : n < N := by by_contra hnot; simp [hnot] at hcat
          exact ⟨n, Finset.mem_Ico.mpr ⟨hearly n hn, hnN⟩, rfl⟩
        · rintro ⟨j, hj, hji⟩
          cases hji
          have hbound := Finset.mem_Ico.mp hj
          exact ⟨hprefix n hbound.1 hbound.2, by simp [hbound.2]⟩
  unfold areaBy
  rw [← Finset.sum_filter, hfilter, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro n hn
    exact tile_area_eq h (hprefix n (Finset.mem_Ico.mp hn).1 (Finset.mem_Ico.mp hn).2)
  · intro i hi j hj hij
    exact PieceId.tile.inj hij

/-- The exact physical-time area ledger (7.1), including the initial cursor
`N = m`. It is derived from the geometric partition and telescoping tile
areas, not supplied as an invariant assumption. -/
theorem four_category_remaining_area {state : State} {m N : ℕ}
    (hm : 1 ≤ m) (hmN : m ≤ N) (h : state.Valid (tailSide m))
    (hprefix : state.HasPlacedPrefix m N) (hearly : state.NoEarlierTiles m) :
    state.areaBy N .primary + state.areaBy N .principal + state.areaBy N .endpoint +
      state.areaBy N .reserved = 1 / (N : ℝ) := by
  have hall := five_category_area_sum (tailSide_nonneg m) h N
  rw [tailSide_sq, placed_area_eq_prefix_sum h m N hprefix hearly,
    Finset.sum_Ico_eq_sum_range] at hall
  have hshift : (∑ j ∈ Finset.range (N - m), tileArea (m + j)) =
      1 / (m : ℝ) - 1 / (N : ℝ) := by
    have hsum := sum_tileArea m (N - m) hm
    have hcast : (m : ℝ) + (N - m : ℕ) = (N : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le hmN
    simpa only [hcast] using hsum
  rw [hshift] at hall
  linarith

theorem initial_hasPlacedPrefix (m : ℕ) (side : ℝ) (hs : 0 ≤ side) :
    (initial side hs).HasPlacedPrefix m m := by intro n hn hn'; omega

theorem initial_noEarlierTiles (m : ℕ) (side : ℝ) (hs : 0 ≤ side) :
    (initial side hs).NoEarlierTiles m := by intro n hn; simp [initial] at hn

theorem advance_cursor {state : State} {m N : ℕ} (h : state.HasPlacedPrefix m N)
    (hnext : PieceId.tile N ∈ state.active) : state.HasPlacedPrefix m (N + 1) := by
  intro n hn hnN
  by_cases heq : n = N
  · simpa only [heq] using hnext
  · exact h n hn (by omega)

theorem refine_keeps_tiles (state : State) (parent : PieceId) (children : Finset PieceId)
    (rectangles : PieceId → Rectangle) (hparent : ∀ n, parent ≠ PieceId.tile n)
    {n : ℕ} (hn : PieceId.tile n ∈ state.active) :
    PieceId.tile n ∈ (state.refine parent children rectangles).active := by
  exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(hparent n).symm, hn⟩)

theorem refine_preserves_prefix {state : State} {m N : ℕ} (h : state.HasPlacedPrefix m N)
    (parent : PieceId) (children : Finset PieceId) (rectangles : PieceId → Rectangle)
    (hparent : ∀ n, parent ≠ PieceId.tile n) :
    (state.refine parent children rectangles).HasPlacedPrefix m N := by
  intro n hn hnN
  exact refine_keeps_tiles state parent children rectangles hparent (h n hn hnN)

theorem refine_preserves_noEarlierTiles {state : State} {m : ℕ} (h : state.NoEarlierTiles m)
    (parent : PieceId) (children : Finset PieceId) (rectangles : PieceId → Rectangle)
    (hnew : ∀ n, PieceId.tile n ∈ children → m ≤ n) :
    (state.refine parent children rectangles).NoEarlierTiles m := by
  intro n hn
  rcases Finset.mem_union.mp hn with hold | hchild
  · exact h n (Finset.mem_of_mem_erase hold)
  · exact hnew n hchild

end State

end

end TailPacking.PackingState
