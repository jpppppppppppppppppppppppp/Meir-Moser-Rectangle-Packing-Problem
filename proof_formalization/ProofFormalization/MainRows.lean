import ProofFormalization.PackingOperations
import ProofFormalization.BinWindows

/-!
# Greedy selection of main rows

The finite-prefix selection is constructed by the first actual capacity
overflow; maximality is a theorem about the selected prefix, not an input.
-/

namespace TailPacking.MainRows

open Set Filter

noncomputable section

def greedyCount (a : ℕ → ℝ) (capacity : ℝ) (hoverflow : ∃ n, capacity < RowPacking.rowOffset a n) : ℕ :=
  Nat.find hoverflow - 1

theorem first_overflow_positive (a : ℕ → ℝ) (capacity : ℝ) (hc : 0 ≤ capacity)
    (hoverflow : ∃ n, capacity < RowPacking.rowOffset a n) : 0 < Nat.find hoverflow := by
  have hspec := Nat.find_spec hoverflow
  by_contra hzero
  have heq : Nat.find hoverflow = 0 := by omega
  rw [heq, RowPacking.prefix_zero] at hspec
  linarith

/-- The actual selected prefix fits, and adding its next member exceeds the
capacity. This also covers an empty selected prefix when the first item is
already too wide. -/
theorem greedy_fits_and_next_overflows (a : ℕ → ℝ) (capacity : ℝ) (hc : 0 ≤ capacity)
    (hoverflow : ∃ n, capacity < RowPacking.rowOffset a n) :
    RowPacking.rowOffset a (greedyCount a capacity hoverflow) ≤ capacity ∧
      capacity < RowPacking.rowOffset a (greedyCount a capacity hoverflow + 1) := by
  have hpos := first_overflow_positive a capacity hc hoverflow
  have hprev : ¬ capacity < RowPacking.rowOffset a (Nat.find hoverflow - 1) :=
    Nat.find_min hoverflow (by omega)
  have hnext := Nat.find_spec hoverflow
  have hind : Nat.find hoverflow - 1 + 1 = Nat.find hoverflow := by omega
  exact ⟨le_of_not_gt hprev, by simpa only [greedyCount, hind] using hnext⟩

theorem greedy_count_lt_bound (a : ℕ → ℝ) (capacity : ℝ) (hc : 0 ≤ capacity)
    (hoverflow : ∃ n, capacity < RowPacking.rowOffset a n) (L : ℕ)
    (hL : capacity < RowPacking.rowOffset a L) : greedyCount a capacity hoverflow < L := by
  have hfind := Nat.find_min' hoverflow hL
  have hpos := first_overflow_positive a capacity hc hoverflow
  unfold greedyCount
  omega

theorem greedy_count_positive (a : ℕ → ℝ) (capacity : ℝ) (hc : 0 ≤ capacity)
    (hoverflow : ∃ n, capacity < RowPacking.rowOffset a n) (hfirst : a 0 ≤ capacity) :
    0 < greedyCount a capacity hoverflow := by
  have hpos := first_overflow_positive a capacity hc hoverflow
  have hspec := Nat.find_spec hoverflow
  have hone : Nat.find hoverflow ≠ 1 := by
    intro heq
    rw [heq, RowPacking.prefix_succ, RowPacking.prefix_zero, zero_add] at hspec
    linarith
  unfold greedyCount
  omega

theorem greedy_maximal (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (capacity : ℝ) (hc : 0 ≤ capacity)
    (hoverflow : ∃ n, capacity < RowPacking.rowOffset a n) (n : ℕ)
    (hn : greedyCount a capacity hoverflow < n) : capacity < RowPacking.rowOffset a n := by
  exact (greedy_fits_and_next_overflows a capacity hc hoverflow).2.trans_le
    (RowPacking.prefix_monotone a ha (by omega))

/-- The endpoint width is controlled using the actual widths in the greedy
prefix, rather than the maximum-width demand formula for inherited rows. -/
theorem greedy_endpoint_bounds (a : ℕ → ℝ) (W reserve : ℝ) (hc : 0 ≤ W - reserve)
    (hoverflow : ∃ n, W - reserve < RowPacking.rowOffset a n) :
    reserve ≤ W - RowPacking.rowOffset a (greedyCount a (W - reserve) hoverflow) ∧
      W - RowPacking.rowOffset a (greedyCount a (W - reserve) hoverflow) <
        reserve + a (greedyCount a (W - reserve) hoverflow) := by
  have h := greedy_fits_and_next_overflows a (W - reserve) hc hoverflow
  rw [RowPacking.prefix_succ] at h
  constructor <;> linarith [h.1, h.2]

def orderedIndices (s : Finset ℕ) (j : ℕ) : ℕ :=
  if hj : j < s.card then s.orderEmbOfFin rfl ⟨j, hj⟩ else 0

theorem orderedIndices_mem (s : Finset ℕ) {j : ℕ} (hj : j < s.card) : orderedIndices s j ∈ s := by
  rw [orderedIndices, dif_pos hj]
  exact s.orderEmbOfFin_mem rfl ⟨j, hj⟩

theorem orderedIndices_strictMonoOn (s : Finset ℕ) : StrictMonoOn (orderedIndices s) (Set.Iio s.card) := by
  intro i hi j hj hij
  change i < s.card at hi
  change j < s.card at hj
  rw [orderedIndices, dif_pos hi, orderedIndices, dif_pos hj]
  exact (s.orderEmbOfFin rfl).strictMono hij

theorem orderedIndices_injective (s : Finset ℕ) : Set.InjOn (orderedIndices s) (Set.Iio s.card) :=
  (orderedIndices_strictMonoOn s).injOn

theorem sum_orderedIndices (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range s.card, f (orderedIndices s j)) = ∑ n ∈ s, f n := by
  classical
  calc
    _ = ∑ j : Fin s.card, f (orderedIndices s j) :=
      (Fin.sum_univ_eq_sum_range (fun j => f (orderedIndices s j)) _).symm
    _ = ∑ j : Fin s.card, f (s.orderEmbOfFin rfl j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [orderedIndices, dif_pos j.isLt]
    _ = ∑ n ∈ s, f n := by
      have h := Finset.sum_image (s := (Finset.univ : Finset (Fin s.card)))
        (f := fun n => f n) (g := s.orderEmbOfFin rfl)
        (fun i hi j hj hij => (s.orderEmbOfFin rfl).injective hij)
      simpa only [Finset.image_orderEmbOfFin_univ] using h.symm

theorem orderedIndices_first (s : Finset ℕ) {S : ℕ} (hS : S ∈ s)
    (hmin : ∀ n ∈ s, S ≤ n) : orderedIndices s 0 = S := by
  have hs : 0 < s.card := Finset.card_pos.mpr ⟨S, hS⟩
  rw [orderedIndices, dif_pos hs, Finset.orderEmbOfFin_zero rfl hs]
  exact le_antisymm (s.min'_le S hS) (s.le_min' ⟨S, hS⟩ S hmin)

def reciprocalWidths (s : Finset ℕ) (j : ℕ) : ℝ := 1 / (orderedIndices s j : ℝ)

structure FiniteGreedySelection (s : Finset ℕ) (W reserve : ℝ) where
  count : ℕ
  positive : 0 < count
  before_end : count < s.card
  fits : RowPacking.rowOffset (reciprocalWidths s) count ≤ W - reserve
  next_overflows : W - reserve < RowPacking.rowOffset (reciprocalWidths s) (count + 1)

/-- Construct the longest fitting prefix of the sorted finite candidate set.
The density analysis below is responsible for supplying the full-set
overflow and first-item-fit inputs to this purely finite selection step. -/
def selectFiniteGreedy (s : Finset ℕ) (W reserve : ℝ) (hc : 0 ≤ W - reserve)
    (hfull : W - reserve < ∑ n ∈ s, (1 / (n : ℝ)))
    (hfirst : reciprocalWidths s 0 ≤ W - reserve) : FiniteGreedySelection s W reserve := by
  have hsum : RowPacking.rowOffset (reciprocalWidths s) s.card = ∑ n ∈ s, (1 / (n : ℝ)) :=
    sum_orderedIndices s (fun n => 1 / (n : ℝ))
  have hoverflow : ∃ n, W - reserve < RowPacking.rowOffset (reciprocalWidths s) n :=
    ⟨s.card, by rw [hsum]; exact hfull⟩
  exact ⟨greedyCount (reciprocalWidths s) (W - reserve) hoverflow,
    greedy_count_positive _ _ hc hoverflow hfirst,
    greedy_count_lt_bound _ _ hc hoverflow s.card (by rw [hsum]; exact hfull),
    (greedy_fits_and_next_overflows _ _ hc hoverflow).1,
    (greedy_fits_and_next_overflows _ _ hc hoverflow).2⟩

namespace FiniteGreedySelection

theorem members_in_candidates {s : Finset ℕ} {W reserve : ℝ}
    (selection : FiniteGreedySelection s W reserve) {j : ℕ} (hj : j < selection.count) :
    orderedIndices s j ∈ s := orderedIndices_mem s (lt_trans hj selection.before_end)

theorem next_in_candidates {s : Finset ℕ} {W reserve : ℝ}
    (selection : FiniteGreedySelection s W reserve) : orderedIndices s selection.count ∈ s :=
  orderedIndices_mem s selection.before_end

theorem selected_indices_distinct {s : Finset ℕ} {W reserve : ℝ}
    (selection : FiniteGreedySelection s W reserve) :
    Set.InjOn (orderedIndices s) (Set.Iio selection.count) := by
  intro i hi j hj hij
  exact orderedIndices_injective s (lt_trans hi selection.before_end)
    (lt_trans hj selection.before_end) hij

theorem endpoint_bounds {s : Finset ℕ} {W reserve : ℝ}
    (selection : FiniteGreedySelection s W reserve) :
    reserve ≤ W - RowPacking.rowOffset (reciprocalWidths s) selection.count ∧
      W - RowPacking.rowOffset (reciprocalWidths s) selection.count <
        reserve + reciprocalWidths s selection.count := by
  have hfits := selection.fits
  have hnext := selection.next_overflows
  rw [RowPacking.prefix_succ] at hnext
  constructor <;> linarith

/-- Members were selected without a row-height parameter. After a fresh
height is supplied and checked, they form the actual row data consumed by the
global `MainRowOperation.start` operation. -/
def toPrescribedRow {s : Finset ℕ} {W reserve : ℝ}
    (selection : FiniteGreedySelection s W reserve) (hr : 0 < reserve)
    (H : ℝ) (hH : 0 < H)
    (hheights : ∀ j < selection.count, tileHeight (orderedIndices s j) false ≤ H) :
    PackingState.RowOperation.PrescribedRow :=
  ⟨W, H, selection.count, orderedIndices s, hH, selection.selected_indices_distinct, hheights, by
    have hfits := selection.fits
    change RowPacking.rowOffset (reciprocalWidths s) selection.count < W
    linarith⟩

end FiniteGreedySelection

theorem binLength_le_power (n : ℕ) : (Bins.binLength n : ℝ) ≤ (n : ℝ) ^ (13 / 20 : ℝ) :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem bin_power_le_self {S : ℝ} (hS : 1 ≤ S) : S ^ (13 / 20 : ℝ) ≤ S := by
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hS
    (show (13 / 20 : ℝ) ≤ 1 by norm_num)

theorem next_bin_start_bound {m b S : ℕ} (hstart : Bins.binStart m b ≤ S) :
    (Bins.binStart m (b + 1) : ℝ) ≤ (S : ℝ) + (S : ℝ) ^ (13 / 20 : ℝ) := by
  have hstartReal : (Bins.binStart m b : ℝ) ≤ S := by exact_mod_cast hstart
  have hpower := Real.rpow_le_rpow (Nat.cast_nonneg (Bins.binStart m b)) hstartReal
    (show (0 : ℝ) ≤ 13 / 20 by norm_num)
  have hlength := binLength_le_power (Bins.binStart m b)
  simp only [Bins.binStart, Nat.cast_add]
  linarith

/-- The end of the next complete bin is at distance at most `3 * S^q` from
the next main position. This is derived from the actual recursive floor bins. -/
theorem two_bin_span {m b S : ℕ} (hS : 1 ≤ S) (hstart : Bins.binStart m b ≤ S) :
    (Bins.binStart m (b + 2) : ℝ) ≤ (S : ℝ) + 3 * (S : ℝ) ^ (13 / 20 : ℝ) := by
  have hSReal : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hfirst := next_bin_start_bound hstart
  have hnext : (Bins.binStart m (b + 1) : ℝ) ≤ 2 * (S : ℝ) := by
    linarith [bin_power_le_self hSReal]
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg (Bins.binStart m (b + 1))) hnext
    (show (0 : ℝ) ≤ 13 / 20 by norm_num)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg S)] at hpow
  have htwo := bin_power_le_self (show (1 : ℝ) ≤ 2 by norm_num)
  have hscale := mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg (Nat.cast_nonneg S) (13 / 20 : ℝ))
  have hlen := binLength_le_power (Bins.binStart m (b + 1))
  have hrec : Bins.binStart m (b + 2) =
      Bins.binStart m (b + 1) + Bins.binLength (Bins.binStart m (b + 1)) := rfl
  rw [hrec, Nat.cast_add]
  linarith

theorem next_bin_length_lower {m b S : ℕ} (hnext : S < Bins.binStart m (b + 1))
    (hlarge : (2 : ℝ) ≤ (S : ℝ) ^ (13 / 20 : ℝ)) :
    (S : ℝ) ^ (13 / 20 : ℝ) / 2 ≤ (Bins.binLength (Bins.binStart m (b + 1)) : ℝ) := by
  have hnextReal : (S : ℝ) ≤ Bins.binStart m (b + 1) := by exact_mod_cast hnext.le
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg S) hnextReal
    (show (0 : ℝ) ≤ 13 / 20 by norm_num)
  have hfloor := Nat.lt_floor_add_one ((Bins.binStart m (b + 1) : ℝ) ^ (13 / 20 : ℝ))
  change (Bins.binStart m (b + 1) : ℝ) ^ (13 / 20 : ℝ) <
    (Bins.binLength (Bins.binStart m (b + 1)) : ℝ) + 1 at hfloor
  linarith

def mainCandidates (main : Set ℕ) (S endpoint : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico S endpoint).filter (fun n => n ∈ main)

theorem mem_mainCandidates (main : Set ℕ) (S endpoint n : ℕ) :
    n ∈ mainCandidates main S endpoint ↔ S ≤ n ∧ n < endpoint ∧ n ∈ main := by
  classical
  simp only [mainCandidates, Finset.mem_filter, Finset.mem_Ico, and_assoc]

theorem complete_next_bin_subset {main : Set ℕ} {m b S : ℕ}
    (hnext : S < Bins.binStart m (b + 1)) :
    mainCandidates main (Bins.binStart m (b + 1)) (Bins.binStart m (b + 2)) ⊆
      mainCandidates main S (Bins.binStart m (b + 2)) := by
  intro n hn
  rw [mem_mainCandidates] at hn ⊢
  exact ⟨hnext.le.trans hn.1, hn.2⟩

/-- At least one tenth of the next complete bin consists of main positions.
Its actual floor length therefore forces the candidate cardinality lower
bound needed for the greedy row. -/
theorem main_candidate_card_lower {main : Set ℕ} {m b S : ℕ}
    (hnext : S < Bins.binStart m (b + 1))
    (hlarge : (2 : ℝ) ≤ (S : ℝ) ^ (13 / 20 : ℝ))
    (hdensity : (Bins.binLength (Bins.binStart m (b + 1)) : ℝ) / 10 ≤
      ((mainCandidates main (Bins.binStart m (b + 1)) (Bins.binStart m (b + 2))).card : ℝ)) :
    (S : ℝ) ^ (13 / 20 : ℝ) / 20 ≤
      ((mainCandidates main S (Bins.binStart m (b + 2))).card : ℝ) := by
  have hlength := next_bin_length_lower hnext hlarge
  have hcardNat := Finset.card_le_card (complete_next_bin_subset (main := main) hnext)
  have hcard : ((mainCandidates main (Bins.binStart m (b + 1)) (Bins.binStart m (b + 2))).card : ℝ) ≤
      ((mainCandidates main S (Bins.binStart m (b + 2))).card : ℝ) := by exact_mod_cast hcardNat
  linarith

def mainReserve (S : ℝ) : ℝ := (1 / 4 : ℝ) * S ^ (-(5 / 4 : ℝ))

theorem mainReserve_pos {S : ℝ} (hS : 0 < S) : 0 < mainReserve S :=
  mul_pos (by norm_num) (Real.rpow_pos_of_pos hS _)

theorem mainReserve_bound {S : ℝ} (hS : 1 ≤ S) : mainReserve S * S ≤ 1 / 4 := by
  have hS0 : 0 < S := lt_of_lt_of_le (by norm_num) hS
  have hp := Real.rpow_le_rpow_of_exponent_le hS (show -(5 / 4 : ℝ) ≤ -1 by norm_num)
  rw [Real.rpow_neg_one] at hp
  have hmul := mul_le_mul_of_nonneg_right hp hS0.le
  rw [inv_mul_cancel₀ hS0.ne'] at hmul
  dsimp [mainReserve]
  nlinarith

structure MainScale (a S : ℝ) : Prop where
  large : 1 ≤ S
  span : 3 * S ^ (13 / 20 : ℝ) ≤ S
  candidates : 40 * Real.sqrt S < S ^ (13 / 20 : ℝ)
  lowerWidth : 4 ≤ a * Real.sqrt S

/-- All quantitative conditions used below hold uniformly beyond one index
threshold, independently of the bin origin, main-position set or history. -/
theorem eventually_mainScale (a : ℝ) (ha : 0 < a) :
    ∀ᶠ S : ℕ in atTop, MainScale a (S : ℝ) := by
  have ht35 : Tendsto (fun S : ℕ => (S : ℝ) ^ (7 / 20 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 20)).comp tendsto_natCast_atTop_atTop
  have ht15 : Tendsto (fun S : ℕ => (S : ℝ) ^ (3 / 20 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 20)).comp tendsto_natCast_atTop_atTop
  have ht50 : Tendsto (fun S : ℕ => a * (S : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop ha ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (1 : ℕ), ht35.eventually (eventually_ge_atTop 3),
    ht15.eventually (eventually_gt_atTop 40), ht50.eventually (eventually_ge_atTop 4)] with S hS h35 h15 h50
  have hSReal : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hS0 : (0 : ℝ) < S := lt_of_lt_of_le (by norm_num) hSReal
  have hpowerSum : (S : ℝ) ^ (13 / 20 : ℝ) * (S : ℝ) ^ (7 / 20 : ℝ) = S := by
    rw [← Real.rpow_add hS0]
    norm_num
  have hpowerSplit : (S : ℝ) ^ (3 / 20 : ℝ) * Real.sqrt S = (S : ℝ) ^ (13 / 20 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hS0]
    norm_num
  refine ⟨hSReal, ?_, ?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left h35 (Real.rpow_nonneg hS0.le (13 / 20 : ℝ))
    rw [hpowerSum] at hmul
    linarith
  · have hmul := mul_lt_mul_of_pos_right h15 (Real.sqrt_pos.mpr hS0)
    rw [hpowerSplit] at hmul
    exact hmul
  · simpa only [Real.sqrt_eq_rpow] using h50

/-- A bin satisfying the complete-bin main-density certificate contains
enough total reciprocal width to force the greedy row to stop before its end. -/
theorem main_candidates_overflow {main : Set ℕ} {m b S : ℕ} {a W : ℝ}
    (hscale : MainScale a (S : ℝ)) (hstart : Bins.binStart m b ≤ S)
    (hnext : S < Bins.binStart m (b + 1))
    (hdensity : (Bins.binLength (Bins.binStart m (b + 1)) : ℝ) / 10 ≤
      ((mainCandidates main (Bins.binStart m (b + 1)) (Bins.binStart m (b + 2))).card : ℝ))
    (hW : W ≤ 1 / Real.sqrt (S : ℝ)) :
    W < ∑ n ∈ mainCandidates main S (Bins.binStart m (b + 2)), (1 / (n : ℝ)) := by
  have hS0 : (0 : ℝ) < S := lt_of_lt_of_le (by norm_num) hscale.large
  have hSnat : 1 ≤ S := by exact_mod_cast hscale.large
  have hroot : 0 < Real.sqrt (S : ℝ) := Real.sqrt_pos.mpr hS0
  have hrootOne : 1 ≤ Real.sqrt (S : ℝ) := by
    simpa using Real.sqrt_le_sqrt hscale.large
  have hlarge : (2 : ℝ) ≤ (S : ℝ) ^ (13 / 20 : ℝ) := by linarith [hscale.candidates]
  have hcard := main_candidate_card_lower hnext hlarge hdensity
  have hend : (Bins.binStart m (b + 2) : ℝ) ≤ 2 * (S : ℝ) :=
    (two_bin_span hSnat hstart).trans (by linarith [hscale.span])
  let candidates := mainCandidates main S (Bins.binStart m (b + 2))
  have hsum : (candidates.card : ℝ) / (2 * (S : ℝ)) ≤
      ∑ n ∈ candidates, (1 / (n : ℝ)) := by
    calc
      _ = ∑ _ ∈ candidates, (1 / (2 * (S : ℝ))) := by simp [div_eq_mul_inv]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro n hn
        have hmem := (mem_mainCandidates main S (Bins.binStart m (b + 2)) n).mp hn
        have hnS : (S : ℝ) ≤ n := by exact_mod_cast hmem.1
        have hnEnd : (n : ℝ) ≤ Bins.binStart m (b + 2) := by exact_mod_cast hmem.2.1.le
        exact one_div_le_one_div_of_le (hS0.trans_le hnS) (hnEnd.trans hend)
  have hsumScaled := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (S : ℝ))).mp hsum
  have hWroot := (le_div_iff₀ hroot).mp hW
  have hWscaled := mul_le_mul_of_nonneg_right hWroot hroot.le
  have hrootSq := Real.sq_sqrt hS0.le
  rw [mul_assoc, ← pow_two, hrootSq, one_mul] at hWscaled
  have hcard' : 2 * Real.sqrt (S : ℝ) < (candidates.card : ℝ) := by
    dsimp [candidates]
    linarith [hscale.candidates]
  change W < ∑ n ∈ candidates, (1 / (n : ℝ))
  nlinarith

theorem main_first_width_fits {S a W : ℝ} (hscale : MainScale a S)
    (hW : a / Real.sqrt S ≤ W) : 1 / S ≤ W - mainReserve S := by
  have hS0 : 0 < S := lt_of_lt_of_le (by norm_num) hscale.large
  have hroot := Real.sqrt_pos.mpr hS0
  have hWroot := (div_le_iff₀ hroot).mp hW
  have hWscaled := mul_le_mul_of_nonneg_right hWroot hroot.le
  have hrootSq := Real.sq_sqrt hS0.le
  have hr := mainReserve_bound hscale.large
  apply (div_le_iff₀ hS0).mpr
  nlinarith [hscale.lowerWidth]


theorem main_start_in_candidates {main : Set ℕ} {m b S : ℕ}
    (hnext : S < Bins.binStart m (b + 1)) (hmain : S ∈ main) :
    S ∈ mainCandidates main S (Bins.binStart m (b + 2)) := by
  rw [mem_mainCandidates]
  exact ⟨le_rfl, hnext.trans_le (Nat.le_add_right _ _), hmain⟩

/-- The actual greedy main row is constructed from main positions in just
these two bins. Neither its membership nor its count uses a height mark. -/
def selectMainRow {main : Set ℕ} {m b S : ℕ} {a W : ℝ}
    (hscale : MainScale a (S : ℝ)) (hstart : Bins.binStart m b ≤ S)
    (hnext : S < Bins.binStart m (b + 1)) (hmain : S ∈ main)
    (hdensity : (Bins.binLength (Bins.binStart m (b + 1)) : ℝ) / 10 ≤
      ((mainCandidates main (Bins.binStart m (b + 1)) (Bins.binStart m (b + 2))).card : ℝ))
    (hWlower : a / Real.sqrt (S : ℝ) ≤ W) (hWupper : W ≤ 1 / Real.sqrt (S : ℝ)) :
    FiniteGreedySelection (mainCandidates main S (Bins.binStart m (b + 2))) W
      (mainReserve (S : ℝ)) := by
  have hS0 : (0 : ℝ) < S := lt_of_lt_of_le (by norm_num) hscale.large
  have hfirst := main_first_width_fits hscale hWlower
  have hzero : 0 ≤ W - mainReserve (S : ℝ) := (by positivity : (0 : ℝ) ≤ 1 / (S : ℝ)).trans hfirst
  refine selectFiniteGreedy _ _ _ hzero ?_ ?_
  · have hfull := main_candidates_overflow hscale hstart hnext hdensity hWupper
    linarith [mainReserve_pos hS0]
  · have hfirstIndex := orderedIndices_first _ (main_start_in_candidates hnext hmain)
      (fun n hn => ((mem_mainCandidates main S (Bins.binStart m (b + 2)) n).mp hn).1)
    simpa only [reciprocalWidths, hfirstIndex] using hfirst

namespace FiniteGreedySelection

/-- Quantitative size of the constructed greedy prefix. Both inequalities
are consequences of the actual reciprocal sums and their first overflow. -/
theorem count_bounds {s : Finset ℕ} {W a S : ℝ}
    (selection : FiniteGreedySelection s W (mainReserve S))
    (hscale : MainScale a S)
    (hindices : ∀ n ∈ s, S ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * S)
    (hWlower : a / Real.sqrt S ≤ W) (hWupper : W ≤ 1 / Real.sqrt S) :
    (a / 2) * Real.sqrt S ≤ (selection.count : ℝ) ∧
      (selection.count : ℝ) ≤ 2 * Real.sqrt S := by
  have hS0 : 0 < S := lt_of_lt_of_le (by norm_num) hscale.large
  have hroot := Real.sqrt_pos.mpr hS0
  have hrootSq := Real.sq_sqrt hS0.le
  have hwidths : ∀ j < selection.count,
      1 / (2 * S) ≤ reciprocalWidths s j ∧ reciprocalWidths s j ≤ 1 / S := by
    intro j hj
    have hn := hindices _ (selection.members_in_candidates hj)
    exact ⟨one_div_le_one_div_of_le (hS0.trans_le hn.1) hn.2,
      one_div_le_one_div_of_le hS0 hn.1⟩
  have hsumLower : (selection.count : ℝ) / (2 * S) ≤
      RowPacking.rowOffset (reciprocalWidths s) selection.count := by
    calc
      _ = ∑ _ ∈ Finset.range selection.count, (1 / (2 * S)) := by simp [div_eq_mul_inv]
      _ ≤ _ := Finset.sum_le_sum (fun j hj => (hwidths j (Finset.mem_range.mp hj)).1)
  have hsumUpper : RowPacking.rowOffset (reciprocalWidths s) selection.count ≤
      (selection.count : ℝ) / S := by
    calc
      _ ≤ ∑ _ ∈ Finset.range selection.count, (1 / S) :=
        Finset.sum_le_sum (fun j hj => (hwidths j (Finset.mem_range.mp hj)).2)
      _ = _ := by simp [div_eq_mul_inv]
  have hnext := (hindices _ selection.next_in_candidates).1
  have hnextWidth : reciprocalWidths s selection.count ≤ 1 / S :=
    one_div_le_one_div_of_le hS0 hnext
  have hWL := (div_le_iff₀ hroot).mp hWlower
  have hWU := (le_div_iff₀ hroot).mp hWupper
  have hWL' := mul_le_mul_of_nonneg_right hWL hroot.le
  have hWU' := mul_le_mul_of_nonneg_right hWU hroot.le
  rw [mul_assoc, ← pow_two, hrootSq] at hWL'
  rw [mul_assoc, ← pow_two, hrootSq, one_mul] at hWU'
  have hr := mainReserve_bound hscale.large
  have hrpos := mainReserve_pos hS0
  have hupperScaled := (div_le_iff₀ (by positivity : 0 < 2 * S)).mp hsumLower
  have hfits := selection.fits
  have hfitScaled := mul_le_mul_of_nonneg_right hfits (by positivity : 0 ≤ 2 * S)
  have hoverflow := selection.next_overflows
  rw [RowPacking.prefix_succ] at hoverflow
  have hnextSum : W - mainReserve S < ((selection.count : ℝ) + 1) / S := by
    calc
      _ < RowPacking.rowOffset (reciprocalWidths s) selection.count + reciprocalWidths s selection.count := hoverflow
      _ ≤ (selection.count : ℝ) / S + 1 / S := add_le_add hsumUpper hnextWidth
      _ = _ := by ring
  have hlowerScaled := (lt_div_iff₀ hS0).mp hnextSum
  constructor
  · nlinarith [hscale.lowerWidth]
  · nlinarith

/-- Every selected member and also the next available main position lie in
the two-bin range. The numerical span is derived from the real bin recursion. -/
theorem two_bin_members {main : Set ℕ} {m b S : ℕ} {a W : ℝ}
    (selection : FiniteGreedySelection (mainCandidates main S (Bins.binStart m (b + 2))) W
      (mainReserve (S : ℝ)))
    (hscale : MainScale a (S : ℝ)) (hstart : Bins.binStart m b ≤ S) :
    ∀ j ≤ selection.count,
      S ≤ orderedIndices (mainCandidates main S (Bins.binStart m (b + 2))) j ∧
      orderedIndices (mainCandidates main S (Bins.binStart m (b + 2))) j ∈ main ∧
      (orderedIndices (mainCandidates main S (Bins.binStart m (b + 2))) j : ℝ) ≤
        (S : ℝ) + 3 * (S : ℝ) ^ (13 / 20 : ℝ) ∧
      (orderedIndices (mainCandidates main S (Bins.binStart m (b + 2))) j : ℝ) ≤ 2 * (S : ℝ) := by
  intro j hj
  have hmem := (mem_mainCandidates main S (Bins.binStart m (b + 2)) _).mp
    (orderedIndices_mem _ (hj.trans_lt selection.before_end))
  have hend := two_bin_span (by exact_mod_cast hscale.large) hstart
  have hjend : (orderedIndices (mainCandidates main S (Bins.binStart m (b + 2))) j : ℝ) ≤
      (Bins.binStart m (b + 2) : ℝ) := by exact_mod_cast hmem.2.1.le
  exact ⟨hmem.1, hmem.2.2, hjend.trans hend, hjend.trans (hend.trans (by linarith [hscale.span]))⟩

end FiniteGreedySelection


theorem orderedIndices_surjective (s : Finset ℕ) {n : ℕ} (hn : n ∈ s) :
    ∃ j < s.card, orderedIndices s j = n := by
  have hrange : n ∈ Set.range (s.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hn
  obtain ⟨j, hj⟩ := hrange
  exact ⟨j.val, j.isLt, by rw [orderedIndices, dif_pos j.isLt]; exact hj⟩

/-- No main position between `S` and the next selected index is skipped.
This identifies the finite-prefix construction with the paper's initial
segment of all main positions, not just an arbitrary two-bin subset. -/
theorem selected_iff_before_next {main : Set ℕ} {S endpoint : ℕ} {W reserve : ℝ}
    (selection : FiniteGreedySelection (mainCandidates main S endpoint) W reserve) (n : ℕ) :
    (∃ j < selection.count, orderedIndices (mainCandidates main S endpoint) j = n) ↔
      S ≤ n ∧ n < orderedIndices (mainCandidates main S endpoint) selection.count ∧ n ∈ main := by
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hmem := (mem_mainCandidates main S endpoint _).mp (selection.members_in_candidates hj)
    exact ⟨hmem.1, orderedIndices_strictMonoOn _ (hj.trans selection.before_end)
      selection.before_end hj, hmem.2.2⟩
  · rintro ⟨hS, hnnext, hnmain⟩
    have hnend := ((mem_mainCandidates main S endpoint _).mp selection.next_in_candidates).2.1
    have hnmem : n ∈ mainCandidates main S endpoint :=
      (mem_mainCandidates main S endpoint n).mpr ⟨hS, hnnext.trans hnend, hnmain⟩
    obtain ⟨j, hj, hjeq⟩ := orderedIndices_surjective _ hnmem
    refine ⟨j, ?_, hjeq⟩
    by_contra hnot
    have hle : selection.count ≤ j := by omega
    have hmono := (orderedIndices_strictMonoOn (mainCandidates main S endpoint)).monotoneOn
      selection.before_end hj hle
    rw [hjeq] at hmono
    omega

/-- A uniform derivative estimate for the power term on `[S,i]`.
This is the analytic estimate hidden in the paper's `O(S^(q-2))`. -/
theorem negative_power_difference {S i : ℝ} (hS : 1 ≤ S) (hSi : S ≤ i) :
    S ^ (-(5 / 4 : ℝ)) - i ^ (-(5 / 4 : ℝ)) ≤
      (5 / 4 : ℝ) * S ^ (-2 : ℝ) * (i - S) := by
  have hS0 : 0 < S := lt_of_lt_of_le (by norm_num) hS
  have hderiv : ∀ x ∈ Set.Icc S i,
      HasDerivWithinAt (fun x : ℝ => x ^ (-(5 / 4 : ℝ)))
        (-(5 / 4 : ℝ) * x ^ (-(5 / 4 : ℝ) - 1)) (Set.Icc S i) x := by
    intro x hx
    exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (hS0.trans_le hx.1)))).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Ico S i,
      ‖-(5 / 4 : ℝ) * x ^ (-(5 / 4 : ℝ) - 1)‖ ≤ (5 / 4 : ℝ) * S ^ (-2 : ℝ) := by
    intro x hx
    have hx0 := hS0.trans_le hx.1
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
    norm_num
    convert (Real.rpow_le_rpow_of_nonpos hS0 hx.1 (by norm_num : -(5 / 4 : ℝ) - 1 ≤ 0)).trans
      (Real.rpow_le_rpow_of_exponent_le hS (by norm_num : -(5 / 4 : ℝ) - 1 ≤ -2)) using 1 <;> norm_num
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound i ⟨hSi, le_rfl⟩
  rw [Real.norm_eq_abs] at h
  linarith [neg_le_abs (i ^ (-(5 / 4 : ℝ)) - S ^ (-(5 / 4 : ℝ)))]

theorem reciprocal_difference {S i : ℝ} (hS : 0 < S) (hSi : S ≤ i) :
    1 / (S + 1) - 1 / (i + 1) ≤ S ^ (-2 : ℝ) * (i - S) := by
  have hi : 0 < i := hS.trans_le hSi
  have hpower : S ^ (-2 : ℝ) = 1 / S ^ 2 := by
    rw [Real.rpow_neg hS.le]
    norm_num
  rw [hpower]
  have hidentity : 1 / (S + 1) - 1 / (i + 1) = (i - S) / ((S + 1) * (i + 1)) := by
    field_simp
    ring
  rw [hidentity]
  calc
    _ ≤ (i - S) / S ^ 2 :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hSi) (sq_pos_of_pos hS) (by nlinarith)
    _ = _ := by ring

/-- Concrete window variation constant `3`, independent of the bin origin
and every choice made in the earlier packing history. -/
theorem upper_window_difference {S i : ℝ} (hS : 1 ≤ S) (hSi : S ≤ i) :
    Windows.windowFunction (11 / 10) S - Windows.windowFunction (11 / 10) i ≤
      3 * S ^ (-2 : ℝ) * (i - S) := by
  have hS0 : 0 < S := lt_of_lt_of_le (by norm_num) hS
  have hr := reciprocal_difference hS0 hSi
  have hp := negative_power_difference hS hSi
  have hp0 := Real.rpow_nonneg hS0.le (-2 : ℝ)
  dsimp [Windows.windowFunction]
  nlinarith [mul_nonneg hp0 (sub_nonneg.mpr hSi)]

def heightMargin (S : ℝ) : ℝ := 10 * S ^ (-(1 / 10 : ℝ))
def markedHeight (S U : ℝ) : ℝ := 1 / (S + 1) + U * S ^ (-(5 / 4 : ℝ))

/-- Membership has already been selected. Every fresh height mark in the
interior interval now gives the exact principal-gap profile simultaneously
for every index in the proved two-bin span. -/
theorem marked_height_admissible {S i : ℕ} {U : ℝ} (hS : 1 ≤ S) (hSi : S ≤ i)
    (hspan : (i : ℝ) ≤ (S : ℝ) + 3 * (S : ℝ) ^ (13 / 20 : ℝ))
    (hUlower : 1 + heightMargin (S : ℝ) ≤ U)
    (hUupper : U ≤ 11 / 10 - heightMargin (S : ℝ)) :
    i ∈ Windows.admissible (markedHeight (S : ℝ) U) := by
  have hSReal : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hS0 : (0 : ℝ) < S := lt_of_lt_of_le (by norm_num) hSReal
  have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hSiReal : (S : ℝ) ≤ i := by exact_mod_cast hSi
  have hp := Real.rpow_pos_of_pos hS0 (-(5 / 4 : ℝ))
  have hmargin : 0 < heightMargin (S : ℝ) := by unfold heightMargin; positivity
  have herror := upper_window_difference hSReal hSiReal
  have herrorSpan := mul_le_mul_of_nonneg_left (show (i : ℝ) - S ≤ 3 * (S : ℝ) ^ (13 / 20 : ℝ) by linarith)
    (show 0 ≤ 3 * (S : ℝ) ^ (-2 : ℝ) by positivity)
  have hpowers : (S : ℝ) ^ (-2 : ℝ) * (S : ℝ) ^ (13 / 20 : ℝ) =
      (S : ℝ) ^ (-(1 / 10 : ℝ)) * (S : ℝ) ^ (-(5 / 4 : ℝ)) := by
    rw [← Real.rpow_add hS0, ← Real.rpow_add hS0]
    norm_num
  have herror' : Windows.windowFunction (11 / 10) (S : ℝ) - Windows.windowFunction (11 / 10) (i : ℝ) ≤
      heightMargin (S : ℝ) * (S : ℝ) ^ (-(5 / 4 : ℝ)) := by
    dsimp [heightMargin]
    nlinarith [mul_pos (Real.rpow_pos_of_pos hS0 (-(1 / 10 : ℝ))) hp]
  refine ⟨by omega, ?_, ?_⟩
  · have hlower := (Windows.windowFunction_strictAntiOn (a := 1) (by norm_num)).antitoneOn
      hS0 hi0 hSiReal
    dsimp [markedHeight, Windows.windowFunction] at *
    nlinarith
  · dsimp [markedHeight, Windows.windowFunction] at *
    nlinarith


structure HeightScale (S : ℝ) : Prop where
  large : 1 ≤ S
  margin : 2 * heightMargin S < 1 / 10
  height : (11 / 10 : ℝ) * S ^ (-(1 / 4 : ℝ)) ≤ 1 / 2
  endpoint : (4 / 3 : ℝ) ≤ S ^ (3 / 4 : ℝ)

theorem eventually_heightScale : ∀ᶠ S : ℕ in atTop, HeightScale (S : ℝ) := by
  have htMargin : Tendsto (fun S : ℕ => 2 * heightMargin (S : ℝ)) atTop (nhds 0) := by
    have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop
    simpa [heightMargin] using tendsto_const_nhds.mul (tendsto_const_nhds.mul ht)
  have htHeight : Tendsto (fun S : ℕ => (11 / 10 : ℝ) * (S : ℝ) ^ (-(1 / 4 : ℝ))) atTop (nhds 0) := by
    have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.mul ht
  have htEnd : Tendsto (fun S : ℕ => (S : ℝ) ^ (3 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    htMargin.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)),
    htHeight.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    htEnd.eventually (eventually_ge_atTop (4 / 3))] with S hS hMargin hHeight hEnd
  exact ⟨by exact_mod_cast hS, hMargin, hHeight.le, hEnd⟩

theorem height_mark_interval_nonempty {S : ℝ} (hscale : HeightScale S) :
    1 + heightMargin S < 11 / 10 - heightMargin S := by linarith [hscale.margin]

theorem marked_height_bounds {S U : ℝ} (hscale : HeightScale S)
    (hUlower : 1 + heightMargin S ≤ U) (hUupper : U ≤ 11 / 10 - heightMargin S) :
    0 < markedHeight S U ∧ markedHeight S U ≤ (3 / 2) / S := by
  have hS0 : 0 < S := lt_of_lt_of_le (by norm_num) hscale.large
  have hmargin : 0 < heightMargin S := by unfold heightMargin; positivity
  have hUpos : 0 < U := by linarith
  have hU : U ≤ 11 / 10 := by linarith
  have hrec : 1 / (S + 1) ≤ 1 / S := one_div_le_one_div_of_le hS0 (by linarith)
  have hrecScaled := (le_div_iff₀ hS0).mp hrec
  have hpower : S ^ (-(5 / 4 : ℝ)) * S = S ^ (-(1 / 4 : ℝ)) := by
    nth_rw 2 [← Real.rpow_one S]
    rw [← Real.rpow_add hS0]
    norm_num
  have hUscaled := mul_le_mul_of_nonneg_right hU (Real.rpow_nonneg hS0.le (-(1 / 4 : ℝ)))
  constructor
  · unfold markedHeight
    positivity
  · apply (le_div_iff₀ hS0).mpr
    dsimp [markedHeight]
    rw [add_mul, mul_assoc, hpower]
    linarith [hscale.height]

theorem three_halves_rpow_lt_two : (3 / 2 : ℝ) ^ (5 / 4 : ℝ) < 2 := by
  apply (Real.rpow_lt_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 4)).mp
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  norm_num

/-- The main reserve `S^(-p)/4` dominates exactly the common inherited-row
reserve `H^p/8`; no unspecified asymptotic constant remains. -/
theorem main_reserve_dominates_height {S H : ℝ} (hS : 0 < S) (hH : 0 ≤ H)
    (hHupper : H ≤ (3 / 2) / S) : (1 / 8 : ℝ) * H ^ (5 / 4 : ℝ) < mainReserve S := by
  have hpower := Real.rpow_le_rpow hH hHupper (by norm_num : (0 : ℝ) ≤ 5 / 4)
  rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2) hS.le] at hpower
  have hp := Real.rpow_pos_of_pos hS (5 / 4 : ℝ)
  have hpower' := (le_div_iff₀ hp).mp hpower
  have hconstant := three_halves_rpow_lt_two
  dsimp [mainReserve]
  rw [Real.rpow_neg hS.le]
  apply (lt_div_iff₀ hp).mpr
  nlinarith

/-- The endpoint upper estimate in the paper actually gives `e < H` once
`S` is large; this is stronger than the recorded `(1+o(1))*H` bound. -/
theorem main_reserve_plus_width_le_lower_window {S : ℝ} (hscale : HeightScale S) :
    mainReserve S + 1 / S ≤ Windows.windowFunction 1 S := by
  have hS0 : 0 < S := lt_of_lt_of_le (by norm_num) hscale.large
  have hgap : 1 / S - 1 / (S + 1) = 1 / (S * (S + 1)) := by
    field_simp
    ring
  have hsmall : 1 / (S * (S + 1)) ≤ S ^ (-2 : ℝ) := by
    have h := one_div_le_one_div_of_le (sq_pos_of_pos hS0) (show S ^ 2 ≤ S * (S + 1) by nlinarith)
    simpa using h
  have hcompare := mul_le_mul_of_nonneg_left hscale.endpoint (Real.rpow_nonneg hS0.le (-2 : ℝ))
  have hpower : S ^ (-2 : ℝ) * S ^ (3 / 4 : ℝ) = S ^ (-(5 / 4 : ℝ)) := by
    rw [← Real.rpow_add hS0]
    norm_num
  rw [hpower] at hcompare
  dsimp [mainReserve, Windows.windowFunction]
  linarith

theorem main_endpoint_height_bounds {main : Set ℕ} {S endpoint : ℕ} {W U : ℝ}
    (selection : FiniteGreedySelection (mainCandidates main S endpoint) W (mainReserve (S : ℝ)))
    (hscale : HeightScale (S : ℝ))
    (hUlower : 1 + heightMargin (S : ℝ) ≤ U) (hUupper : U ≤ 11 / 10 - heightMargin (S : ℝ)) :
    (1 / 8 : ℝ) * (markedHeight (S : ℝ) U) ^ (5 / 4 : ℝ) <
      W - RowPacking.rowOffset (reciprocalWidths (mainCandidates main S endpoint)) selection.count ∧
    W - RowPacking.rowOffset (reciprocalWidths (mainCandidates main S endpoint)) selection.count <
      markedHeight (S : ℝ) U := by
  have hS0 : (0 : ℝ) < S := lt_of_lt_of_le (by norm_num) hscale.large
  have hH := marked_height_bounds hscale hUlower hUupper
  have hreserve := main_reserve_dominates_height hS0 hH.1.le hH.2
  have he := selection.endpoint_bounds
  have hnext := ((mem_mainCandidates main S endpoint _).mp selection.next_in_candidates).1
  have hnextReal : (S : ℝ) ≤ orderedIndices (mainCandidates main S endpoint) selection.count := by
    exact_mod_cast hnext
  have hwidth := one_div_le_one_div_of_le hS0 hnextReal
  have hupper := main_reserve_plus_width_le_lower_window hscale
  have hmargin : 0 < heightMargin (S : ℝ) := by unfold heightMargin; positivity
  have hHlower : Windows.windowFunction 1 (S : ℝ) ≤ markedHeight (S : ℝ) U := by
    dsimp [Windows.windowFunction, markedHeight]
    nlinarith [Real.rpow_pos_of_pos hS0 (-(5 / 4 : ℝ))]
  exact ⟨hreserve.trans_le he.1, he.2.trans_le ((add_le_add (le_refl (mainReserve (S : ℝ))) hwidth).trans (hupper.trans hHlower))⟩


/-- The sole combinatorial input from legal bin quotas: at least one tenth
of every complete bin remains designated as main positions. -/
def DenseMainPositions (main : Set ℕ) (m : ℕ) : Prop :=
  ∀ b, (Bins.binLength (Bins.binStart m b) : ℝ) / 10 ≤
    ((mainCandidates main (Bins.binStart m b) (Bins.binStart m (b + 1))).card : ℝ)

/-- Concrete finite data returned by the main-row construction, together
with proved certificates. The count is a genuine maximal reciprocal prefix. -/
structure MainRowBatch (main : Set ℕ) (m S : ℕ) (a W : ℝ) where
  bin : ℕ
  bin_start : Bins.binStart m bin ≤ S
  bin_end : S < Bins.binStart m (bin + 1)
  scale : MainScale a (S : ℝ)
  height_scale : HeightScale (S : ℝ)
  selection : FiniteGreedySelection (mainCandidates main S (Bins.binStart m (bin + 2))) W
    (mainReserve (S : ℝ))
  first_index : orderedIndices (mainCandidates main S (Bins.binStart m (bin + 2))) 0 = S
  count_lower : (a / 2) * Real.sqrt (S : ℝ) ≤ (selection.count : ℝ)
  count_upper : (selection.count : ℝ) ≤ 2 * Real.sqrt (S : ℝ)

def buildMainRowBatch {main : Set ℕ} {m S : ℕ} {a W : ℝ}
    (hm : 1 ≤ m) (hmS : m ≤ S) (hmain : S ∈ main)
    (hdense : DenseMainPositions main m) (hscale : MainScale a (S : ℝ))
    (hheight : HeightScale (S : ℝ))
    (hWlower : a / Real.sqrt (S : ℝ) ≤ W) (hWupper : W ≤ 1 / Real.sqrt (S : ℝ)) :
    MainRowBatch main m S a W := by
  let hbin := Bins.exists_containing_bin m hm S hmS
  let b := Classical.choose hbin
  have hb := (Classical.choose_spec hbin).1
  have hnext := (Classical.choose_spec hbin).2
  have hdensity := hdense (b + 1)
  let selection := selectMainRow hscale hb hnext hmain hdensity hWlower hWupper
  have hindices : ∀ n ∈ mainCandidates main S (Bins.binStart m (b + 2)),
      (S : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * (S : ℝ) := by
    intro n hn
    have hmem := (mem_mainCandidates main S (Bins.binStart m (b + 2)) n).mp hn
    have hnend : (n : ℝ) ≤ Bins.binStart m (b + 2) := by exact_mod_cast hmem.2.1.le
    have hspan := two_bin_span (by exact_mod_cast hscale.large) hb
    exact ⟨by exact_mod_cast hmem.1, by linarith [hscale.span]⟩
  have hcount := selection.count_bounds hscale hindices hWlower hWupper
  exact ⟨b, hb, hnext, hscale, hheight, selection,
    orderedIndices_first _ (main_start_in_candidates hnext hmain)
      (fun n hn => ((mem_mainCandidates main S (Bins.binStart m (b + 2)) n).mp hn).1),
    hcount.1, hcount.2⟩

/-- Quantified form of Lemma 5.1: one threshold works for every legal main
set, every bin origin, and every reservoir width in the paper's interval. -/
theorem eventually_main_row_batch (a : ℝ) (ha : 0 < a) :
    ∀ᶠ S : ℕ in atTop, ∀ (main : Set ℕ) (m : ℕ) (W : ℝ),
      1 ≤ m → m ≤ S → S ∈ main → DenseMainPositions main m →
      a / Real.sqrt (S : ℝ) ≤ W → W ≤ 1 / Real.sqrt (S : ℝ) →
      Nonempty (MainRowBatch main m S a W) := by
  filter_upwards [eventually_mainScale a ha, eventually_heightScale] with S hscale hheight
  intro main m W hm hmS hmain hdense hWlower hWupper
  exact ⟨buildMainRowBatch hm hmS hmain hdense hscale hheight hWlower hWupper⟩

namespace MainRowBatch

def indices {main : Set ℕ} {m S : ℕ} {a W : ℝ} (batch : MainRowBatch main m S a W) : ℕ → ℕ :=
  orderedIndices (mainCandidates main S (Bins.binStart m (batch.bin + 2)))

def members {main : Set ℕ} {m S : ℕ} {a W : ℝ} (batch : MainRowBatch main m S a W) : Finset ℕ :=
  (Finset.range batch.selection.count).image batch.indices

theorem members_card {main : Set ℕ} {m S : ℕ} {a W : ℝ} (batch : MainRowBatch main m S a W) :
    batch.members.card = batch.selection.count := by
  rw [members, Finset.card_image_of_injOn, Finset.card_range]
  exact fun i hi j hj hij => batch.selection.selected_indices_distinct
    (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij

theorem member_bounds {main : Set ℕ} {m S : ℕ} {a W : ℝ} (batch : MainRowBatch main m S a W)
    {n : ℕ} (hn : n ∈ batch.members) :
    S ≤ n ∧ n ∈ main ∧ (n : ℝ) ≤ (S : ℝ) + 3 * (S : ℝ) ^ (13 / 20 : ℝ) ∧
      (n : ℝ) ≤ 2 * (S : ℝ) := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
  exact batch.selection.two_bin_members batch.scale batch.bin_start j (Finset.mem_range.mp hj).le

theorem marked_members_admissible {main : Set ℕ} {m S : ℕ} {a W U : ℝ}
    (batch : MainRowBatch main m S a W)
    (hUlower : 1 + heightMargin (S : ℝ) ≤ U) (hUupper : U ≤ 11 / 10 - heightMargin (S : ℝ)) :
    ∀ n ∈ batch.members, n ∈ Windows.admissible (markedHeight (S : ℝ) U) := by
  intro n hn
  have hnBounds := batch.member_bounds hn
  exact marked_height_admissible (by exact_mod_cast batch.scale.large) hnBounds.1
    hnBounds.2.2.1 hUlower hUupper

/-- This is the actual planar row input to `MainRowOperation.start`. The
row's set of indices was already fixed in `batch`, independently of `U`. -/
def toPrescribedRow {main : Set ℕ} {m S : ℕ} {a W U : ℝ}
    (batch : MainRowBatch main m S a W)
    (hUlower : 1 + heightMargin (S : ℝ) ≤ U) (hUupper : U ≤ 11 / 10 - heightMargin (S : ℝ)) :
    PackingState.RowOperation.PrescribedRow := by
  have hH := marked_height_bounds batch.height_scale hUlower hUupper
  have hS0 : (0 : ℝ) < S := lt_of_lt_of_le (by norm_num) batch.scale.large
  refine batch.selection.toPrescribedRow (mainReserve_pos hS0) _ hH.1 ?_
  intro j hj
  have hjmem : batch.indices j ∈ batch.members := Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
  have hadm := batch.marked_members_admissible hUlower hUupper _ hjmem
  have hp := Real.rpow_nonneg (Nat.cast_nonneg (batch.indices j)) (-(5 / 4 : ℝ))
  have hprof := (Windows.admissible_iff_profile _ _).mp hadm
  change 1 / ((batch.indices j + 1 : ℕ) : ℝ) ≤ markedHeight (S : ℝ) U
  simp only [Nat.cast_add, Nat.cast_one]
  linarith [hprof.2.1]

theorem marked_endpoint_bounds {main : Set ℕ} {m S : ℕ} {a W U : ℝ}
    (batch : MainRowBatch main m S a W)
    (hUlower : 1 + heightMargin (S : ℝ) ≤ U) (hUupper : U ≤ 11 / 10 - heightMargin (S : ℝ)) :
    (1 / 8 : ℝ) * (markedHeight (S : ℝ) U) ^ (5 / 4 : ℝ) <
      (batch.toPrescribedRow hUlower hUupper).endpoint ∧
      (batch.toPrescribedRow hUlower hUupper).endpoint < markedHeight (S : ℝ) U := by
  exact main_endpoint_height_bounds batch.selection batch.height_scale hUlower hUupper


theorem members_card_lower {main : Set ℕ} {m S : ℕ} {a W : ℝ}
    (batch : MainRowBatch main m S a W) :
    (a / 2) * (S : ℝ) ^ (1 / 2 : ℝ) ≤ (batch.members.card : ℝ) := by
  rw [batch.members_card]
  simpa only [Real.sqrt_eq_rpow] using batch.count_lower

theorem principal_gaps_geometry {main : Set ℕ} {m S : ℕ} {a W U : ℝ}
    (batch : MainRowBatch main m S a W)
    (hUlower : 1 + heightMargin (S : ℝ) ≤ U) (hUupper : U ≤ 11 / 10 - heightMargin (S : ℝ))
    {n : ℕ} (hn : n ∈ batch.members) :
    let g := markedHeight (S : ℝ) U - 1 / ((n : ℝ) + 1)
    0 < g ∧ g < 1 / (n : ℝ) ∧ 1 / (n : ℝ) ≤ 16 * g ^ (4 / 5 : ℝ) := by
  have hroot : 1 ≤ Real.sqrt (S : ℝ) := by simpa using Real.sqrt_le_sqrt batch.scale.large
  have hpower := bin_power_le_self batch.scale.large
  have hS16 : (16 : ℝ) ≤ S := by linarith [batch.scale.candidates]
  have hnS := (batch.member_bounds hn).1
  have hn16 : 16 ≤ n := le_trans (by exact_mod_cast hS16) hnS
  have hprof := (Windows.admissible_iff_profile _ _).mp (batch.marked_members_admissible hUlower hUupper n hn)
  exact RowPacking.principal_natural_width_closure hn16 hprof.2.1 hprof.2.2

theorem endpoint_children_geometry {main : Set ℕ} {m S : ℕ} {a W U theta : ℝ}
    (batch : MainRowBatch main m S a W)
    (hUlower : 1 + heightMargin (S : ℝ) ≤ U) (hUupper : U ≤ 11 / 10 - heightMargin (S : ℝ))
    (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ)) :
    let H := markedHeight (S : ℝ) U
    let e := (batch.toPrescribedRow hUlower hUupper).endpoint
    (0 < theta * e ∧ theta * e < (3 / 4 : ℝ) * H ∧ H ≤ 16 * (theta * e) ^ (4 / 5 : ℝ)) ∧
    (0 < (1 - theta) * e ∧ (1 - theta) * e < (3 / 4 : ℝ) * H ∧
      H ≤ 16 * ((1 - theta) * e) ^ (4 / 5 : ℝ)) := by
  have hH := marked_height_bounds batch.height_scale hUlower hUupper
  have he := batch.marked_endpoint_bounds hUlower hUupper
  apply RowPacking.endpoint_natural_width_closure hH.1 he.1.le _ htLower htUpper
  dsimp [Geometry.eta]
  linarith [he.2]

end MainRowBatch

end

end TailPacking.MainRows
