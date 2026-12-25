import ProofFormalization.ReservedArea
import ProofFormalization.DustArea
import ProofFormalization.GlobalBudgets

/-!
# Primary area from the actual finite geometric partition

Waiting principal gaps retain their source index; waiting endpoints use their
actual shorter side. The only area identity used is derived from coverage and
disjoint interiors in `PackingState`.
-/

namespace TailPacking.PrimaryAreaBounds

open Set Filter PackingState

noncomputable section

def principalSources (state : State) : Finset ℕ :=
  state.active.preimage PieceId.principal (fun _ _ _ _ h => PieceId.principal.inj h)

def endpointIds (state : State) : Finset ℕ :=
  state.active.preimage PieceId.endpoint (fun _ _ _ _ h => PieceId.endpoint.inj h)

theorem mem_principalSources (state : State) (i : ℕ) :
    i ∈ principalSources state ↔ PieceId.principal i ∈ state.active := by
  simp only [principalSources, Finset.mem_preimage]

theorem mem_endpointIds (state : State) (i : ℕ) :
    i ∈ endpointIds state ↔ PieceId.endpoint i ∈ state.active := by
  simp only [endpointIds, Finset.mem_preimage]

theorem principal_area_eq_sum (state : State) (N : ℕ) :
    state.areaBy N .principal =
      ∑ i ∈ principalSources state, (state.rectangles (.principal i)).area := by
  have hfilter : state.active.filter (fun i => State.categoryAt N i = .principal) =
      (principalSources state).image PieceId.principal := by
    ext i
    cases i with
    | primary => simp [State.categoryAt]
    | tile n => by_cases hn : n < N <;> simp [State.categoryAt, hn]
    | endpoint n => simp [State.categoryAt]
    | principal n => simp [State.categoryAt, mem_principalSources]
  unfold State.areaBy
  rw [← Finset.sum_filter, hfilter, Finset.sum_image]
  intro i hi j hj hij
  exact PieceId.principal.inj hij

theorem endpoint_area_eq_sum (state : State) (N : ℕ) :
    state.areaBy N .endpoint =
      ∑ i ∈ endpointIds state, (state.rectangles (.endpoint i)).area := by
  have hfilter : state.active.filter (fun i => State.categoryAt N i = .endpoint) =
      (endpointIds state).image PieceId.endpoint := by
    ext i
    cases i with
    | primary => simp [State.categoryAt]
    | tile n => by_cases hn : n < N <;> simp [State.categoryAt, hn]
    | principal n => simp [State.categoryAt]
    | endpoint n => simp [State.categoryAt, mem_endpointIds]
  unfold State.areaBy
  rw [← Finset.sum_filter, hfilter, Finset.sum_image]
  intro i hi j hj hij
  exact PieceId.endpoint.inj hij

theorem state_principal_area_bound (state : State) (N : ℕ) (gapHeight : ℕ → ℝ)
    {t : ℝ} (ht : 0 < t)
    (hsource : ∀ i ∈ principalSources state, 1 ≤ i)
    (hprofile : ∀ i ∈ principalSources state,
      (i : ℝ) ^ (-(5 / 4 : ℝ)) ≤ gapHeight i ∧
        gapHeight i ≤ (11 / 10 : ℝ) * (i : ℝ) ^ (-(5 / 4 : ℝ)))
    (harea : ∀ i ∈ principalSources state,
      (state.rectangles (.principal i)).area = (1 / (i : ℝ)) * gapHeight i)
    (hwaiting : ∀ i ∈ principalSources state, gapHeight i ≤ t) :
    state.areaBy N .principal ≤ Reservoir.dustCoefficient * t + 2 * t ^ (9 / 5 : ℝ) := by
  rw [principal_area_eq_sum]
  have heq : (∑ i ∈ principalSources state, (state.rectangles (.principal i)).area) =
      ∑ i ∈ principalSources state, (1 / (i : ℝ)) * gapHeight i :=
    Finset.sum_congr rfl harea
  rw [heq]
  exact DustArea.principal_gap_area_bound _ gapHeight ht hsource hprofile hwaiting

theorem rectangle_area_le_short_bound (r : Rectangle) {t : ℝ}
    (hshort : min r.width r.height ≤ t) : r.area ≤ t * (r.width + r.height) := by
  by_cases horder : r.width ≤ r.height
  · rw [min_eq_left horder] at hshort
    have h := Reservoir.endpoint_area_from_semiperimeter
      r.height_nonnegative r.width_nonnegative hshort
    simpa only [Rectangle.area, mul_comm, add_comm] using h
  · rw [min_eq_right (le_of_not_ge horder)] at hshort
    exact Reservoir.endpoint_area_from_semiperimeter r.width_nonnegative r.height_nonnegative hshort

theorem state_endpoint_area_bound (state : State) (N : ℕ) {t budget : ℝ} (ht : 0 ≤ t)
    (hwaiting : ∀ i ∈ endpointIds state,
      min (state.rectangles (.endpoint i)).width (state.rectangles (.endpoint i)).height ≤ t)
    (hbudget : (endpointIds state).sum (fun i =>
      (state.rectangles (.endpoint i)).width + (state.rectangles (.endpoint i)).height) ≤ budget) :
    state.areaBy N .endpoint ≤ t * budget := by
  rw [endpoint_area_eq_sum]
  calc
    _ ≤ (endpointIds state).sum (fun i =>
        t * ((state.rectangles (.endpoint i)).width + (state.rectangles (.endpoint i)).height)) :=
      Finset.sum_le_sum (fun i hi => rectangle_area_le_short_bound _ (hwaiting i hi))
    _ = t * (endpointIds state).sum (fun i =>
        (state.rectangles (.endpoint i)).width + (state.rectangles (.endpoint i)).height) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hbudget ht

def areaError (N : ℝ) : ℝ :=
  (2 * (Reservoir.dustCoefficient + Reservoir.endpointBudget) + 5) * N ^ (-(1 / 4 : ℝ)) +
    (2 * (2 : ℝ) ^ (9 / 5 : ℝ)) * N ^ (-(4 / 5 : ℝ))

theorem areaError_tendsto : Tendsto areaError atTop (nhds 0) := by
  have hfirst := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).const_mul
    (2 * (Reservoir.dustCoefficient + Reservoir.endpointBudget) + 5)
  have hsecond := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 4 / 5 by norm_num)).const_mul
    (2 * (2 : ℝ) ^ (9 / 5 : ℝ))
  simpa only [areaError, mul_zero, add_zero] using hfirst.add hsecond

/-- Explicit error estimate at physical index `N`. -/
theorem nonprimary_area_envelope {N : ℕ} (hN : 1 ≤ N)
    (htwo : Windows.windowFunction (11 / 10) N ≤ 2 / (N : ℝ)) :
    (Reservoir.dustCoefficient + Reservoir.endpointBudget) * Windows.windowFunction (11 / 10) N +
      2 * Windows.windowFunction (11 / 10) N ^ (9 / 5 : ℝ) +
      5 * (N : ℝ) ^ (-(5 / 4 : ℝ)) ≤
        (Reservoir.dustCoefficient + Reservoir.endpointBudget + areaError N) / N := by
  have hnpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hd : 0 ≤ Reservoir.dustCoefficient + Reservoir.endpointBudget := by
    have hd := Reservoir.dust_coefficient_bounds.1
    norm_num [Reservoir.endpointBudget]
    linarith
  have htpos : 0 ≤ Windows.windowFunction (11 / 10) N := by
    unfold Windows.windowFunction
    positivity
  have hfirst := mul_le_mul_of_nonneg_left (Sources.windowFunction_upper_explicit N hN) hd
  have hsecond := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow htpos htwo (show (0 : ℝ) ≤ 9 / 5 by norm_num)) (by norm_num : (0 : ℝ) ≤ 2)
  have hpower1 : (N : ℝ) ^ (-(5 / 4 : ℝ)) = (N : ℝ) ^ (-(1 / 4 : ℝ)) / N := by
    have h := Real.rpow_sub hnpos (-(1 / 4 : ℝ)) 1
    norm_num at h
    exact h
  have hpower2 : (2 / (N : ℝ)) ^ (9 / 5 : ℝ) =
      (2 : ℝ) ^ (9 / 5 : ℝ) * (N : ℝ) ^ (-(4 / 5 : ℝ)) / N := by
    rw [Real.div_rpow (by norm_num) (Nat.cast_nonneg N)]
    have hpow : (N : ℝ) ^ (-(4 / 5 : ℝ)) / N = (N : ℝ) ^ (-(9 / 5 : ℝ)) := by
      have h := Real.rpow_sub hnpos (-(4 / 5 : ℝ)) 1
      norm_num at h
      exact h.symm
    calc
      _ = (2 : ℝ) ^ (9 / 5 : ℝ) * (N : ℝ) ^ (-(9 / 5 : ℝ)) := by
        rw [Real.rpow_neg (Nat.cast_nonneg N)]
        ring
      _ = _ := by rw [← hpow]; ring
  calc
    _ ≤ (Reservoir.dustCoefficient + Reservoir.endpointBudget) *
        ((1 + 2 * (N : ℝ) ^ (-(1 / 4 : ℝ))) / N) + 2 * (2 / (N : ℝ)) ^ (9 / 5 : ℝ) +
        5 * (N : ℝ) ^ (-(5 / 4 : ℝ)) := add_le_add (add_le_add hfirst hsecond) le_rfl
    _ = _ := by
      rw [hpower1, hpower2]
      unfold areaError
      ring

/-- The geometric facts about the currently waiting pieces. These are the
local protocol invariants to be established by the construction, rather than
assumptions about a primary-area bound or about random future success. -/
structure WaitingGeometry (state : State) (N : ℕ) (gapHeight : ℕ → ℝ) : Prop where
  source_positive : ∀ i ∈ principalSources state, 1 ≤ i
  principal_profile : ∀ i ∈ principalSources state,
    (i : ℝ) ^ (-(5 / 4 : ℝ)) ≤ gapHeight i ∧
      gapHeight i ≤ (11 / 10 : ℝ) * (i : ℝ) ^ (-(5 / 4 : ℝ))
  principal_area : ∀ i ∈ principalSources state,
    (state.rectangles (.principal i)).area = (1 / (i : ℝ)) * gapHeight i
  principal_waiting : ∀ i ∈ principalSources state,
    gapHeight i ≤ Windows.windowFunction (11 / 10) N
  endpoint_waiting : ∀ i ∈ endpointIds state,
    min (state.rectangles (.endpoint i)).width (state.rectangles (.endpoint i)).height ≤
      Windows.windowFunction (11 / 10) N
  endpoint_budget : (endpointIds state).sum (fun i =>
    (state.rectangles (.endpoint i)).width + (state.rectangles (.endpoint i)).height) ≤
      Reservoir.endpointBudget
  reserved_span : ∀ i : ℕ, PieceId.tile i ∈ state.active → N ≤ i →
    (i : ℝ) ≤ N + 3 * (N : ℝ) ^ (3 / 4 : ℝ)

theorem state_primary_area_bounds {state : State} {m N : ℕ}
    (hm : 1 ≤ m) (hmN : m ≤ N) (hvalid : state.Valid (tailSide m))
    (hprefix : state.HasPlacedPrefix m N) (hearly : state.NoEarlierTiles m)
    (gapHeight : ℕ → ℝ) (hwaiting : WaitingGeometry state N gapHeight)
    (htwo : Windows.windowFunction (11 / 10) N ≤ 2 / (N : ℝ)) :
    (1 - Reservoir.dustCoefficient - Reservoir.endpointBudget - areaError N) / N ≤
        state.areaBy N .primary ∧ state.areaBy N .primary ≤ 1 / (N : ℝ) := by
  have hn1 := hm.trans hmN
  have hnpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have htpos : 0 < Windows.windowFunction (11 / 10) N := by
    unfold Windows.windowFunction
    positivity
  have hp := state_principal_area_bound state N gapHeight htpos hwaiting.source_positive
    hwaiting.principal_profile hwaiting.principal_area hwaiting.principal_waiting
  have he := state_endpoint_area_bound state N htpos.le hwaiting.endpoint_waiting hwaiting.endpoint_budget
  have hr := ReservedArea.state_reserved_area_bound hvalid hn1 hwaiting.reserved_span
  have hbound := nonprimary_area_envelope hn1 htwo
  have hledger := State.four_category_remaining_area hm hmN hvalid hprefix hearly
  constructor
  · have hnonprimary : state.areaBy N .principal + state.areaBy N .endpoint +
        state.areaBy N .reserved ≤
        (Reservoir.dustCoefficient + Reservoir.endpointBudget + areaError N) / N := by
      nlinarith
    have heq : (1 - Reservoir.dustCoefficient - Reservoir.endpointBudget - areaError N) / N =
        1 / (N : ℝ) - (Reservoir.dustCoefficient + Reservoir.endpointBudget + areaError N) / N := by ring
    rw [heq]
    linarith
  · exact Reservoir.primary_area_upper_bound hledger (state.areaBy_nonnegative N .principal)
      (state.areaBy_nonnegative N .endpoint) (state.areaBy_nonnegative N .reserved)

/-- Uniform version of (7.2), with an explicit arbitrary error instead of an
uninterpreted asymptotic symbol. The threshold is independent of the state. -/
theorem eventually_state_primary_area_bounds {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ m : ℕ, 1 ≤ m → m ≤ N →
      ∀ state : State, state.Valid (tailSide m) → state.HasPlacedPrefix m N → state.NoEarlierTiles m →
      ∀ gapHeight : ℕ → ℝ, WaitingGeometry state N gapHeight →
      (1 - Reservoir.dustCoefficient - Reservoir.endpointBudget - epsilon) / N ≤
        state.areaBy N .primary ∧ state.areaBy N .primary ≤ 1 / (N : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := Sources.eventually_windowFunction_upper_two
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((areaError_tendsto.comp tendsto_natCast_atTop_atTop).eventually_lt_const hepsilon)
  refine ⟨max 1 (max N₁ N₂), le_max_left _ _, ?_⟩
  intro N hN m hm hmN state hvalid hprefix hearly gapHeight hwaiting
  have hN₁' : N₁ ≤ N := (le_max_left N₁ N₂).trans ((le_max_right _ _).trans hN)
  have hN₂' : N₂ ≤ N := (le_max_right N₁ N₂).trans ((le_max_right _ _).trans hN)
  have hb := state_primary_area_bounds hm hmN hvalid hprefix hearly gapHeight hwaiting (hN₁ N hN₁')
  have herr := hN₂ N hN₂'
  change areaError N < epsilon at herr
  refine ⟨?_, hb.2⟩
  exact (div_le_div_of_nonneg_right (by linarith :
    1 - Reservoir.dustCoefficient - Reservoir.endpointBudget - epsilon ≤
      1 - Reservoir.dustCoefficient - Reservoir.endpointBudget - areaError N)
    (Nat.cast_nonneg N)).trans hb.1

theorem eventually_primary_area_one_tenth :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ m : ℕ, 1 ≤ m → m ≤ N →
      ∀ state : State, state.Valid (tailSide m) → state.HasPlacedPrefix m N → state.NoEarlierTiles m →
      ∀ gapHeight : ℕ → ℝ, WaitingGeometry state N gapHeight →
      (1 / 10 : ℝ) / N ≤ state.areaBy N .primary ∧ state.areaBy N .primary ≤ 1 / (N : ℝ) := by
  let epsilon := 1 - Reservoir.dustCoefficient - Reservoir.endpointBudget - (1 / 10 : ℝ)
  have hepsilon : 0 < epsilon := by
    have hd := Reservoir.dust_coefficient_bounds.2.1
    dsimp [epsilon, Reservoir.endpointBudget]
    linarith
  obtain ⟨N₀, hN₀, hbound⟩ := eventually_state_primary_area_bounds hepsilon
  refine ⟨N₀, hN₀, ?_⟩
  intro N hN m hm hmN state hvalid hprefix hearly gapHeight hwaiting
  have h := hbound N hN m hm hmN state hvalid hprefix hearly gapHeight hwaiting
  have heq : 1 - Reservoir.dustCoefficient - Reservoir.endpointBudget - epsilon = (1 / 10 : ℝ) := by
    dsimp [epsilon]
    ring
  simpa only [heq] using h

theorem primary_area_eq_rectangle (state : State) (N : ℕ)
    (hprimary : PieceId.primary ∈ state.active) :
    state.areaBy N .primary = (state.rectangles .primary).area := by
  unfold State.areaBy
  rw [Finset.sum_eq_single .primary]
  · simp [State.categoryAt]
  · intro i hi hne
    cases i with
    | primary => exact (hne rfl).elim
    | tile n => by_cases hn : n < N <;> simp [State.categoryAt, hn]
    | principal n => simp [State.categoryAt]
    | endpoint n => simp [State.categoryAt]
  · exact fun hnot => (hnot hprimary).elim

/-- A primary area fraction of one tenth and aspect ratio at most two
improve the provisional width constant one tenth to one fifth. -/
theorem primary_width_improvement (r : Rectangle) {N : ℕ} (hN : 1 ≤ N)
    (hratio : max r.width r.height ≤ 2 * min r.width r.height)
    (hareaLower : (1 / 10 : ℝ) / N ≤ r.area) (hareaUpper : r.area ≤ 1 / (N : ℝ)) :
    (1 / 5 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ min r.width r.height ∧
      min r.width r.height ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hnpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hw : 0 ≤ min r.width r.height := le_min r.width_nonnegative r.height_nonnegative
  have hwh : min r.width r.height ≤ max r.width r.height := min_le_max
  have harea : min r.width r.height * max r.width r.height = r.area := min_mul_max _ _
  have hlowprod := mul_le_mul_of_nonneg_left hratio hw
  have hupprod := mul_le_mul_of_nonneg_left hwh hw
  rw [harea] at hlowprod hupprod
  have hpow : ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / (N : ℝ) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
    norm_num [Real.rpow_neg_one]
  have hp : 0 < (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hnpos _
  have hfraction : (1 / 10 : ℝ) / N = (1 / 10 : ℝ) * (1 / (N : ℝ)) := by ring
  rw [hfraction] at hareaLower
  constructor <;> nlinarith [one_div_pos.mpr hnpos]

end

end TailPacking.PrimaryAreaBounds
