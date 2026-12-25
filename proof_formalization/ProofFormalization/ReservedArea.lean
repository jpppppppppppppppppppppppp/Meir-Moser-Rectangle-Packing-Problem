import ProofFormalization.CausalBounds
import ProofFormalization.PackingState
import ProofFormalization.Reservoir

/-!
# Reserved future tiles in a global geometric state

The current cursor lies between a started row's first index and each future
reserved index. This removes the dependence on how many rows remain open.
-/

namespace TailPacking.ReservedArea

open Set PackingState

noncomputable section

def reservedIndices (state : State) (N : ℕ) : Finset ℕ :=
  (state.active.preimage PieceId.tile (fun _ _ _ _ h => PieceId.tile.inj h)).filter (N ≤ ·)

theorem mem_reservedIndices (state : State) (N i : ℕ) :
    i ∈ reservedIndices state N ↔ PieceId.tile i ∈ state.active ∧ N ≤ i := by
  simp only [reservedIndices, Finset.mem_filter, Finset.mem_preimage]

theorem reserved_area_eq_sum {side : ℝ} {state : State} (h : state.Valid side) (N : ℕ) :
    state.areaBy N .reserved = ∑ i ∈ reservedIndices state N, tileArea i := by
  have hfilter : state.active.filter (fun i => State.categoryAt N i = .reserved) =
      (reservedIndices state N).image PieceId.tile := by
    ext i
    cases i with
    | primary => simp [State.categoryAt]
    | principal n => simp [State.categoryAt]
    | endpoint n => simp [State.categoryAt]
    | tile n =>
        simp only [Finset.mem_filter, State.categoryAt, Finset.mem_image]
        constructor
        · rintro ⟨hn, hcategory⟩
          have hN : N ≤ n := by by_contra hnN; simp [show n < N by omega] at hcategory
          exact ⟨n, (mem_reservedIndices state N n).mpr ⟨hn, hN⟩, rfl⟩
        · rintro ⟨j, hj, heq⟩
          cases heq
          obtain ⟨hn, hN⟩ := (mem_reservedIndices state N n).mp hj
          exact ⟨hn, by simp [show ¬ n < N by omega]⟩
  unfold State.areaBy
  rw [← Finset.sum_filter, hfilter, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro i hi
    exact State.tile_area_eq h ((mem_reservedIndices state N i).mp hi).1
  · intro i hi j hj hij
    exact PieceId.tile.inj hij

theorem inherited_future_index_span {H : ℝ} (hH : 0 < H)
    (hsmall : H ≤ 1 / (40 : ℝ) ^ 4) {first N i : ℕ}
    (hfirst : first ∈ Windows.admissible H) (hi : i ∈ Windows.admissible H)
    (hstarted : first ≤ N) :
    (i : ℝ) ≤ N + (N : ℝ) ^ (3 / 4 : ℝ) := by
  have hspan := (abs_le.mp (CausalBounds.admissible_index_span hH hsmall hfirst hi)).2
  have hfirstN : (first : ℝ) ≤ N := by exact_mod_cast hstarted
  have hpower := Real.rpow_le_rpow (Nat.cast_nonneg first) hfirstN
    (show (0 : ℝ) ≤ 3 / 4 by norm_num)
  linarith

theorem main_future_index_span {first N i : ℕ} (hN : 1 ≤ N) (hstarted : first ≤ N)
    (hspan : (i : ℝ) ≤ first + 3 * (first : ℝ) ^ (13 / 20 : ℝ)) :
    (i : ℝ) ≤ N + 3 * (N : ℝ) ^ (3 / 4 : ℝ) := by
  have hfirstN : (first : ℝ) ≤ N := by exact_mod_cast hstarted
  have hpower := Real.rpow_le_rpow (Nat.cast_nonneg first) hfirstN
    (show (0 : ℝ) ≤ 13 / 20 by norm_num)
  have hexponent := Real.rpow_le_rpow_of_exponent_le
    (show (1 : ℝ) ≤ N by exact_mod_cast hN)
    (show (13 / 20 : ℝ) ≤ 3 / 4 by norm_num)
  linarith

/-- Both kinds of rows give one common range for every reserved future
index; the number of simultaneously open rows does not appear. -/
theorem future_index_span {N i : ℕ} (hN : 1 ≤ N)
    (hrow :
      (∃ first : ℕ, first ≤ N ∧
        (i : ℝ) ≤ first + 3 * (first : ℝ) ^ (13 / 20 : ℝ)) ∨
      (∃ (first : ℕ) (H : ℝ), first ≤ N ∧ 0 < H ∧ H ≤ 1 / (40 : ℝ) ^ 4 ∧
        first ∈ Windows.admissible H ∧ i ∈ Windows.admissible H)) :
    (i : ℝ) ≤ N + 3 * (N : ℝ) ^ (3 / 4 : ℝ) := by
  rcases hrow with ⟨first, hstarted, hspan⟩ | ⟨first, H, hstarted, hH, hsmall, hfirst, hi⟩
  · exact main_future_index_span hN hstarted hspan
  · have h := inherited_future_index_span hH hsmall hfirst hi hstarted
    have hp := Real.rpow_nonneg (Nat.cast_nonneg N) (3 / 4 : ℝ)
    linarith

theorem finite_reserved_area_bound (indices : Finset ℕ) {N : ℕ} (hN : 1 ≤ N)
    (hindices : ∀ i ∈ indices, N ≤ i ∧ (i : ℝ) ≤ N + 3 * (N : ℝ) ^ (3 / 4 : ℝ)) :
    (∑ i ∈ indices, tileArea i) ≤ 5 * (N : ℝ) ^ (-(5 / 4 : ℝ)) := by
  let span : ℕ := ⌈3 * (N : ℝ) ^ (3 / 4 : ℝ)⌉₊
  have hnpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hspan : ∀ i ∈ indices, N ≤ i ∧ i ≤ N + span := by
    intro i hi
    refine ⟨(hindices i hi).1, ?_⟩
    have hceil : 3 * (N : ℝ) ^ (3 / 4 : ℝ) ≤ (span : ℝ) := Nat.le_ceil _
    have hreal : (i : ℝ) ≤ (N : ℝ) + span := by linarith [(hindices i hi).2]
    exact_mod_cast hreal
  have hbound := Reservoir.reserved_area_interval_bound indices hN hspan
  have hceil : (span : ℝ) < 3 * (N : ℝ) ^ (3 / 4 : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hpower := Real.one_le_rpow hn1 (show (0 : ℝ) ≤ 3 / 4 by norm_num)
  have hnum : (span : ℝ) + 1 ≤ 5 * (N : ℝ) ^ (3 / 4 : ℝ) := by linarith
  have hscaled := hbound.trans (div_le_div_of_nonneg_right hnum (sq_nonneg (N : ℝ)))
  have heq : (N : ℝ) ^ (3 / 4 : ℝ) / (N : ℝ) ^ 2 = (N : ℝ) ^ (-(5 / 4 : ℝ)) := by
    rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_sub hnpos]
    norm_num
  calc
    _ ≤ (5 * (N : ℝ) ^ (3 / 4 : ℝ)) / (N : ℝ) ^ 2 := hscaled
    _ = 5 * ((N : ℝ) ^ (3 / 4 : ℝ) / (N : ℝ) ^ 2) := by ring
    _ = _ := by rw [heq]

theorem state_reserved_area_bound {side : ℝ} {state : State} (h : state.Valid side)
    {N : ℕ} (hN : 1 ≤ N)
    (hspan : ∀ i : ℕ, PieceId.tile i ∈ state.active → N ≤ i →
      (i : ℝ) ≤ N + 3 * (N : ℝ) ^ (3 / 4 : ℝ)) :
    state.areaBy N .reserved ≤ 5 * (N : ℝ) ^ (-(5 / 4 : ℝ)) := by
  rw [reserved_area_eq_sum h]
  apply finite_reserved_area_bound _ hN
  intro i hi
  obtain ⟨hactive, hfuture⟩ := (mem_reservedIndices state N i).mp hi
  exact ⟨hfuture, hspan i hactive hfuture⟩

end

end TailPacking.ReservedArea
