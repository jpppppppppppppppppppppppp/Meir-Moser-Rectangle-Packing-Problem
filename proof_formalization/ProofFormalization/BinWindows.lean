import ProofFormalization.WindowAsymptotics
import ProofFormalization.Quotas
import ProofFormalization.Geometry

/-!
# Consecutive bins and deletion of boundary portions

The bin lengths are the floors prescribed by equation (4.1), not ceilings.
The retained indices are defined by the actual complete-bin condition.
-/

namespace TailPacking.Bins

open Set

noncomputable def binLength (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (13 / 20 : ℝ)⌋₊

noncomputable def binStart (m : ℕ) : ℕ → ℕ
  | 0 => m
  | k + 1 => binStart m k + binLength (binStart m k)

theorem binLength_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ binLength n := by
  unfold binLength
  apply Nat.le_floor
  simpa only [Nat.cast_one] using Real.one_le_rpow (x := (n : ℝ)) (z := (13 / 20 : ℝ))
    (by exact_mod_cast hn) (by norm_num)

theorem binStart_lower (m : ℕ) (hm : 1 ≤ m) (k : ℕ) : m + k ≤ binStart m k := by
  induction k with
  | zero => simp [binStart]
  | succ k ih =>
    have h := binLength_pos (binStart m k) (by omega)
    simp only [binStart]
    omega

theorem binStart_strictMono (m : ℕ) (hm : 1 ≤ m) : StrictMono (binStart m) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h := binLength_pos (binStart m k) (by have := binStart_lower m hm k; omega)
  simp only [binStart]
  omega

theorem exists_containing_bin (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (hmn : m ≤ n) :
    ∃ k : ℕ, binStart m k ≤ n ∧ n < binStart m (k + 1) := by
  have hex : ∃ k : ℕ, n < binStart m (k + 1) := by
    refine ⟨n, ?_⟩
    have h := binStart_lower m hm (n + 1)
    omega
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with hz | hp
  · simpa [hz, binStart] using hmn
  · have hprev : ¬ n < binStart m ((Nat.find hex - 1) + 1) :=
      Nat.find_min hex (by omega)
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hex), not_lt] using hprev

def isRetained (start : ℕ → ℕ) (a b n : ℕ) : Prop :=
  ∃ k : ℕ, start k ≤ n ∧ n < start (k + 1) ∧ a ≤ start k ∧ start (k + 1) ≤ b

noncomputable def retainedIndices (start : ℕ → ℕ) (a b : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico a b).filter (isRetained start a b)

theorem retainedIndices_subset (start : ℕ → ℕ) (a b : ℕ) :
    retainedIndices start a b ⊆ Finset.Ico a b := by
  classical
  exact Finset.filter_subset _ _

theorem retainedIndices_card_le (start : ℕ → ℕ) (a b : ℕ) :
    (retainedIndices start a b).card ≤ b - a := by
  simpa only [Nat.card_Ico] using Finset.card_le_card (retainedIndices_subset start a b)

/-- Points at least `M` from each endpoint belong to complete bins. -/
theorem core_subset_retained (start : ℕ → ℕ) (a b M : ℕ)
    (hcover : ∀ n ∈ Finset.Ico a b, ∃ k, start k ≤ n ∧ n < start (k + 1))
    (hlength : ∀ k n, n ∈ Finset.Ico a b → start k ≤ n → n < start (k + 1) →
      start (k + 1) ≤ start k + M) :
    Finset.Ico (a + M) (b - M) ⊆ retainedIndices start a b := by
  classical
  intro n hn
  have hn' := Finset.mem_Ico.mp hn
  have hnI : n ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  obtain ⟨k, hkn, hnk⟩ := hcover n hnI
  have hlen := hlength k n hnI hkn hnk
  exact Finset.mem_filter.mpr ⟨hnI, k, hkn, hnk, by omega, by omega⟩

/-- At most two boundary portions, each of length at most `M`, are deleted. -/
theorem retained_length_loss (start : ℕ → ℕ) (a b M : ℕ)
    (hcover : ∀ n ∈ Finset.Ico a b, ∃ k, start k ≤ n ∧ n < start (k + 1))
    (hlength : ∀ k n, n ∈ Finset.Ico a b → start k ≤ n → n < start (k + 1) →
      start (k + 1) ≤ start k + M) :
    (b - a) - (retainedIndices start a b).card ≤ 2 * M := by
  have h := Finset.card_le_card (core_subset_retained start a b M hcover hlength)
  rw [Nat.card_Ico] at h
  omega

noncomputable def windowLeft (H : ℝ) : ℕ := sInf (Windows.admissible H)

noncomputable def windowRight (H : ℝ) : ℕ := sSup (Windows.admissible H) + 1

theorem admissible_eq_Ico (H : ℝ) (hne : (Windows.admissible H).Nonempty)
    (hf : (Windows.admissible H).Finite) :
    Windows.admissible H = (↑(Finset.Ico (windowLeft H) (windowRight H)) : Set ℕ) := by
  ext n
  simp only [Finset.mem_coe, Finset.mem_Ico, windowLeft, windowRight]
  constructor
  · intro hn
    have hu := le_csSup hf.bddAbove hn
    exact ⟨Nat.sInf_le hn, by omega⟩
  · rintro ⟨hl, hu⟩
    exact Windows.admissible_between (Nat.sInf_mem hne) (hne.csSup_mem hf) hl (by omega)

noncomputable def retainedWindow (m : ℕ) (H : ℝ) : Finset ℕ :=
  retainedIndices (binStart m) (windowLeft H) (windowRight H)

theorem binLength_bound (s : ℝ) (hs : 0 ≤ s) (n : ℕ) (hn : (n : ℝ) ≤ 2 * s) :
    (binLength n : ℝ) ≤ 2 * s ^ (13 / 20 : ℝ) := by
  have hfloor := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) (13 / 20 : ℝ))
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg n) hn (show (0 : ℝ) ≤ 13 / 20 by norm_num)
  have htwo : (2 : ℝ) ^ (13 / 20 : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show (1 : ℝ) ≤ 2 by norm_num) (show (13 / 20 : ℝ) ≤ 1 by norm_num)
  rw [Real.mul_rpow (show (0 : ℝ) ≤ 2 by norm_num) hs] at hpow
  exact hfloor.trans (hpow.trans (mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hs _)))

theorem window_indices_comparable (s : ℝ) (hs : (40 : ℝ) ^ 4 ≤ s)
    (n : ℕ) (hn : n ∈ Windows.admissible (1 / s)) : s ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * s := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 40 ^ 4) hs
  let t := s ^ (1 / 4 : ℝ)
  have ht : 40 ≤ t := by
    have h := Real.rpow_le_rpow (show (0 : ℝ) ≤ 40 ^ 4 by norm_num) hs
      (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    simpa only [Windows.fourth_root_fourth_power (show (0 : ℝ) ≤ 40 by norm_num)] using h
  have ht4 : t ^ 4 = s := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast hs0.le]
    norm_num
  have ht0 : 0 < t := by linarith
  have hwin : n ∈ Windows.admissible (1 / t ^ 4) := by simpa only [ht4] using hn
  obtain ⟨hl, hu⟩ := Windows.admissible_outer_bounds t (by linarith) n hwin
  have h1 := mul_nonneg (show 0 ≤ t - 2 by linarith) (sq_nonneg t)
  have h2 := mul_nonneg (show 0 ≤ t - 11 / 10 by linarith) (pow_nonneg ht0.le 3)
  constructor <;> nlinarith [ht4]

/-- The loss bound is now applied to the actual recursive bins and actual job window. -/
theorem retainedWindow_loss_bound (s : ℝ) (hs : (40 : ℝ) ^ 4 ≤ s)
    (m : ℕ) (hm : 1 ≤ m) (hms : (m : ℝ) ≤ s) :
    (((Windows.admissible (1 / s)).ncard : ℝ) - (retainedWindow m (1 / s)).card) ≤
      6 * s ^ (13 / 20 : ℝ) := by
  classical
  have he := Windows.uniform_window_estimates_reciprocal s hs
  have hwin := admissible_eq_Ico (1 / s) he.nonempty he.finite
  have hs1 : 1 ≤ s := (show (1 : ℝ) ≤ 40 ^ 4 by norm_num).trans hs
  have hs0 : 0 ≤ s := by linarith
  let M := ⌈2 * s ^ (13 / 20 : ℝ)⌉₊
  have hM : (M : ℝ) ≤ 3 * s ^ (13 / 20 : ℝ) := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ 2 * s ^ (13 / 20 : ℝ) by positivity)
    have hp := Real.one_le_rpow hs1 (show (0 : ℝ) ≤ 13 / 20 by norm_num)
    dsimp [M]
    linarith
  have hcover : ∀ n ∈ Finset.Ico (windowLeft (1 / s)) (windowRight (1 / s)),
      ∃ k, binStart m k ≤ n ∧ n < binStart m (k + 1) := by
    intro n hn
    have hnwin : n ∈ Windows.admissible (1 / s) := by rw [hwin]; exact hn
    have hns := (window_indices_comparable s hs n hnwin).1
    apply exists_containing_bin m hm n
    exact_mod_cast hms.trans hns
  have hlength : ∀ k n, n ∈ Finset.Ico (windowLeft (1 / s)) (windowRight (1 / s)) →
      binStart m k ≤ n → n < binStart m (k + 1) →
      binStart m (k + 1) ≤ binStart m k + M := by
    intro k n hn hkn _
    have hnwin : n ∈ Windows.admissible (1 / s) := by rw [hwin]; exact hn
    have hnu := (window_indices_comparable s hs n hnwin).2
    have hku : (binStart m k : ℝ) ≤ 2 * s :=
      (show (binStart m k : ℝ) ≤ n by exact_mod_cast hkn).trans hnu
    have hlen : binLength (binStart m k) ≤ M := by
      have h := (binLength_bound s hs0 _ hku).trans (Nat.le_ceil (2 * s ^ (13 / 20 : ℝ)))
      exact_mod_cast h
    simp only [binStart]
    omega
  have hloss := retained_length_loss (binStart m) (windowLeft (1 / s)) (windowRight (1 / s))
    M hcover hlength
  have hret := retainedIndices_card_le (binStart m) (windowLeft (1 / s)) (windowRight (1 / s))
  have hcard : (Windows.admissible (1 / s)).ncard = windowRight (1 / s) - windowLeft (1 / s) := by
    rw [hwin, Set.ncard_coe_finset, Nat.card_Ico]
  have hreal : ((windowRight (1 / s) - windowLeft (1 / s) : ℕ) : ℝ) -
      (retainedWindow m (1 / s)).card ≤ 2 * (M : ℝ) := by
    have h := (show (((windowRight (1 / s) - windowLeft (1 / s)) -
      (retainedIndices (binStart m) (windowLeft (1 / s)) (windowRight (1 / s))).card : ℕ) : ℝ) ≤
        ((2 * M : ℕ) : ℝ) by exact_mod_cast hloss)
    rw [Nat.cast_sub hret, Nat.cast_mul, Nat.cast_ofNat] at h
    exact h
  rw [hcard]
  linarith

theorem window_card_comparable (s : ℝ) (hs : (100 : ℝ) ^ 4 ≤ s) :
    (1 / 20 : ℝ) * s ^ (3 / 4 : ℝ) ≤ (Windows.admissible (1 / s)).ncard ∧
      ((Windows.admissible (1 / s)).ncard : ℝ) ≤ (1 / 5 : ℝ) * s ^ (3 / 4 : ℝ) := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 100 ^ 4) hs
  let t := s ^ (1 / 4 : ℝ)
  have ht : 100 ≤ t := by
    have h := Real.rpow_le_rpow (show (0 : ℝ) ≤ 100 ^ 4 by norm_num) hs
      (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    simpa only [Windows.fourth_root_fourth_power (show (0 : ℝ) ≤ 100 by norm_num)] using h
  have ht4 : t ^ 4 = s := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast hs0.le]
    norm_num
  have ht3 : t ^ 3 = s ^ (3 / 4 : ℝ) := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast hs0.le]
    norm_num
  have hc := abs_le.mp (Windows.admissible_card_error t (by linarith))
  rw [ht4] at hc
  have h := mul_nonneg (show 0 ≤ t - 100 by linarith) (sq_nonneg t)
  rw [← ht3]
  constructor <;> nlinarith [sq_nonneg (t - 1)]

theorem retainedWindow_card_le (s : ℝ) (hs : (40 : ℝ) ^ 4 ≤ s) (m : ℕ) :
    (retainedWindow m (1 / s)).card ≤ (Windows.admissible (1 / s)).ncard := by
  have he := Windows.uniform_window_estimates_reciprocal s hs
  rw [admissible_eq_Ico (1 / s) he.nonempty he.finite, Set.ncard_coe_finset, Nat.card_Ico]
  exact retainedIndices_card_le _ _ _

/-- The actual retained length has relative loss at most `120 s^(-1/10)`. -/
theorem retainedWindow_relative_loss (s : ℝ) (hs : (100 : ℝ) ^ 4 ≤ s)
    (m : ℕ) (hm : 1 ≤ m) (hms : (m : ℝ) ≤ s) :
    0 ≤ 1 - ((retainedWindow m (1 / s)).card : ℝ) / (Windows.admissible (1 / s)).ncard ∧
      1 - ((retainedWindow m (1 / s)).card : ℝ) / (Windows.admissible (1 / s)).ncard ≤
        120 * s ^ (-(1 / 10 : ℝ)) := by
  have hs40 : (40 : ℝ) ^ 4 ≤ s := (show (40 : ℝ) ^ 4 ≤ 100 ^ 4 by norm_num).trans hs
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 100 ^ 4) hs
  have hlow := (window_card_comparable s hs).1
  have hL : (0 : ℝ) < (Windows.admissible (1 / s)).ncard :=
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 20) (Real.rpow_pos_of_pos hs0 _)).trans_le hlow
  have hret : ((retainedWindow m (1 / s)).card : ℝ) ≤ (Windows.admissible (1 / s)).ncard := by
    exact_mod_cast retainedWindow_card_le s hs40 m
  have hloss := retainedWindow_loss_bound s hs40 m hm hms
  have hpow : s ^ (3 / 4 : ℝ) * s ^ (-(1 / 10 : ℝ)) = s ^ (13 / 20 : ℝ) := by
    rw [← Real.rpow_add hs0]
    norm_num
  have hmul := mul_le_mul_of_nonneg_right hlow (Real.rpow_nonneg hs0.le (-(1 / 10 : ℝ)))
  have hbound : 6 * s ^ (13 / 20 : ℝ) ≤
      120 * ((Windows.admissible (1 / s)).ncard : ℝ) * s ^ (-(1 / 10 : ℝ)) := by
    nlinarith [hpow]
  have heq : 1 - ((retainedWindow m (1 / s)).card : ℝ) / (Windows.admissible (1 / s)).ncard =
      (((Windows.admissible (1 / s)).ncard : ℝ) - (retainedWindow m (1 / s)).card) /
        (Windows.admissible (1 / s)).ncard := by
    field_simp
  rw [heq]
  constructor
  · exact div_nonneg (sub_nonneg.mpr hret) hL.le
  · apply (div_le_iff₀ hL).mpr
    nlinarith [hloss, hbound]

/-- A single scale, independent of the initial integer `m`, guarantees complete bins. -/
theorem eventually_retainedWindow_nonempty :
    ∃ S₀ : ℝ, ∀ s : ℝ, S₀ ≤ s → ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ s →
      (retainedWindow m (1 / s)).Nonempty := by
  have hlim : Filter.Tendsto (fun s : ℝ => 120 * s ^ (-(1 / 10 : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using Filter.Tendsto.const_mul 120
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 10 by norm_num))
  obtain ⟨S₁, hS₁⟩ := Filter.eventually_atTop.mp (hlim.eventually_lt_const zero_lt_one)
  refine ⟨max ((100 : ℝ) ^ 4) S₁, ?_⟩
  intro s hs m hm hms
  have hs100 := (le_max_left ((100 : ℝ) ^ 4) S₁).trans hs
  have hs1 := (le_max_right ((100 : ℝ) ^ 4) S₁).trans hs
  have hr := (retainedWindow_relative_loss s hs100 m hm hms).2
  have hsmall := hS₁ s hs1
  apply Finset.card_pos.mp
  by_contra h
  have hz : (retainedWindow m (1 / s)).card = 0 := by omega
  simp only [hz, Nat.cast_zero, zero_div, sub_zero] at hr
  linarith

/-- Complete disjoint bins cannot have greater total length than their containing interval. -/
theorem sum_complete_bin_lengths (start : ℕ → ℕ) (hstart : StrictMono start)
    (a b : ℕ) (S : Finset ℕ)
    (hwhole : ∀ k ∈ S, a ≤ start k ∧ start (k + 1) ≤ b) :
    ∑ k ∈ S, (start (k + 1) - start k) ≤ b - a := by
  classical
  have hd : (S : Set ℕ).PairwiseDisjoint (fun k => Finset.Ico (start k) (start (k + 1))) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro n hni hnj
    have hi := Finset.mem_Ico.mp hni
    have hj := Finset.mem_Ico.mp hnj
    rcases lt_or_gt_of_ne hij with hij | hji
    · have h := hstart.monotone (show i + 1 ≤ j by omega)
      omega
    · have h := hstart.monotone (show j + 1 ≤ i by omega)
      omega
  have hsub : S.biUnion (fun k => Finset.Ico (start k) (start (k + 1))) ⊆ Finset.Ico a b := by
    intro n hn
    obtain ⟨k, hk, hnk⟩ := Finset.mem_biUnion.mp hn
    have h := hwhole k hk
    have hn' := Finset.mem_Ico.mp hnk
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hd, Nat.card_Ico] at hcard
  simpa only [Nat.card_Ico] using hcard

noncomputable def completeBins (m : ℕ) (H : ℝ) : Finset ℕ :=
  (Finset.range (windowRight H + 1)).filter
    (fun k => windowLeft H ≤ binStart m k ∧ binStart m (k + 1) ≤ windowRight H)

theorem mem_completeBins_iff (m : ℕ) (hm : 1 ≤ m) (H : ℝ) (k : ℕ) :
    k ∈ completeBins m H ↔
      windowLeft H ≤ binStart m k ∧ binStart m (k + 1) ≤ windowRight H := by
  simp only [completeBins, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    have hk := binStart_lower m hm (k + 1)
    exact ⟨by omega, h⟩

theorem complete_bin_start_in_window (m : ℕ) (hm : 1 ≤ m) (H : ℝ)
    (hne : (Windows.admissible H).Nonempty) (hf : (Windows.admissible H).Finite)
    (k : ℕ) (hk : k ∈ completeBins m H) : binStart m k ∈ Windows.admissible H := by
  have h := (mem_completeBins_iff m hm H k).mp hk
  have hl := binStart_strictMono m hm (Nat.lt_succ_self k)
  rw [admissible_eq_Ico H hne hf]
  exact Finset.mem_Ico.mpr ⟨h.1, hl.trans_le h.2⟩

/-- A job has at most `s^(1/10)` complete bins at sufficiently large scale. -/
theorem completeBins_card_bound (s : ℝ) (hs : (100 : ℝ) ^ 4 ≤ s) (m : ℕ) (hm : 1 ≤ m) :
    ((completeBins m (1 / s)).card : ℝ) ≤ s ^ (1 / 10 : ℝ) := by
  have hs40 : (40 : ℝ) ^ 4 ≤ s := (show (40 : ℝ) ^ 4 ≤ 100 ^ 4 by norm_num).trans hs
  have hs1 : 1 ≤ s := (show (1 : ℝ) ≤ 100 ^ 4 by norm_num).trans hs
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 100 ^ 4) hs
  have he := Windows.uniform_window_estimates_reciprocal s hs40
  have hp2 : 2 ≤ s ^ (13 / 20 : ℝ) := by
    have hquarter : 2 ≤ s ^ (1 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow (show (0 : ℝ) ≤ 2 ^ 4 by norm_num)
        ((show (2 : ℝ) ^ 4 ≤ 100 ^ 4 by norm_num).trans hs)
        (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      simpa only [Windows.fourth_root_fourth_power (show (0 : ℝ) ≤ 2 by norm_num)] using h
    exact hquarter.trans (Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num))
  have hlow : ∀ k ∈ completeBins m (1 / s),
      (1 / 2 : ℝ) * s ^ (13 / 20 : ℝ) ≤ (binLength (binStart m k) : ℝ) := by
    intro k hk
    have hn := complete_bin_start_in_window m hm (1 / s) he.nonempty he.finite k hk
    have hns := (window_indices_comparable s hs40 _ hn).1
    have hpow := Real.rpow_le_rpow hs0.le hns (show (0 : ℝ) ≤ 13 / 20 by norm_num)
    have hfloor := Nat.lt_floor_add_one ((binStart m k : ℝ) ^ (13 / 20 : ℝ))
    dsimp [binLength]
    linarith
  have hsum := sum_complete_bin_lengths (binStart m) (binStart_strictMono m hm)
    (windowLeft (1 / s)) (windowRight (1 / s)) (completeBins m (1 / s))
    (fun k hk => (mem_completeBins_iff m hm _ k).mp hk)
  have hdiff (k : ℕ) : binStart m (k + 1) - binStart m k = binLength (binStart m k) := by
    simp [binStart]
  simp_rw [hdiff] at hsum
  have hcard : (Windows.admissible (1 / s)).ncard = windowRight (1 / s) - windowLeft (1 / s) := by
    rw [admissible_eq_Ico _ he.nonempty he.finite, Set.ncard_coe_finset, Nat.card_Ico]
  rw [← hcard] at hsum
  have hsumreal : (∑ k ∈ completeBins m (1 / s), (binLength (binStart m k) : ℝ)) ≤
      (Windows.admissible (1 / s)).ncard := by exact_mod_cast hsum
  have hsumlow := Finset.sum_le_sum hlow
  simp only [Finset.sum_const, nsmul_eq_mul] at hsumlow
  have hcardup := (window_card_comparable s hs).2
  have hp : 0 < s ^ (13 / 20 : ℝ) := Real.rpow_pos_of_pos hs0 _
  have hprod : s ^ (1 / 10 : ℝ) * s ^ (13 / 20 : ℝ) = s ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hs0]
    norm_num
  apply (mul_le_mul_iff_right₀ hp).mp
  nlinarith [Real.rpow_nonneg hs0.le (3 / 4 : ℝ)]

theorem completeBins_biUnion_eq_retainedWindow (m : ℕ) (hm : 1 ≤ m) (H : ℝ) :
    (completeBins m H).biUnion (fun k => Finset.Ico (binStart m k) (binStart m (k + 1))) =
      retainedWindow m H := by
  classical
  ext n
  constructor
  · intro hn
    obtain ⟨k, hk, hnk⟩ := Finset.mem_biUnion.mp hn
    have hk' := (mem_completeBins_iff m hm H k).mp hk
    have hn' := Finset.mem_Ico.mp hnk
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Ico.mpr ⟨hk'.1.trans hn'.1, hn'.2.trans_le hk'.2⟩,
      k, hn'.1, hn'.2, hk'.1, hk'.2⟩
  · intro hn
    have hn' := Finset.mem_filter.mp hn
    obtain ⟨k, hkn, hnk, hak, hkb⟩ := hn'.2
    exact Finset.mem_biUnion.mpr ⟨k, (mem_completeBins_iff m hm H k).mpr ⟨hak, hkb⟩,
      Finset.mem_Ico.mpr ⟨hkn, hnk⟩⟩

/-- The retained length is exactly the sum of the lengths used in the quota denominator. -/
theorem completeBins_length_sum (m : ℕ) (hm : 1 ≤ m) (H : ℝ) :
    ∑ k ∈ completeBins m H, binLength (binStart m k) = (retainedWindow m H).card := by
  classical
  have hd : (↑(completeBins m H) : Set ℕ).PairwiseDisjoint
      (fun k => Finset.Ico (binStart m k) (binStart m (k + 1))) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro n hni hnj
    have hi := Finset.mem_Ico.mp hni
    have hj := Finset.mem_Ico.mp hnj
    rcases lt_or_gt_of_ne hij with hij | hji
    · have h := (binStart_strictMono m hm).monotone (show i + 1 ≤ j by omega)
      omega
    · have h := (binStart_strictMono m hm).monotone (show j + 1 ≤ i by omega)
      omega
  have h := Finset.card_biUnion hd
  rw [completeBins_biUnion_eq_retainedWindow m hm H] at h
  simp only [Nat.card_Ico, binStart, Nat.add_sub_cancel_left] at h
  exact h.symm

theorem eventually_retainedWindow_card_lower :
    ∃ S₀ : ℝ, ∀ s : ℝ, S₀ ≤ s → ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ s →
      (1 / 40 : ℝ) * s ^ (3 / 4 : ℝ) ≤ (retainedWindow m (1 / s)).card := by
  have hlim : Filter.Tendsto (fun s : ℝ => 120 * s ^ (-(1 / 10 : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using Filter.Tendsto.const_mul 120
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 10 by norm_num))
  obtain ⟨S₁, hS₁⟩ := Filter.eventually_atTop.mp
    (hlim.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num))
  refine ⟨max ((100 : ℝ) ^ 4) S₁, ?_⟩
  intro s hs m hm hms
  have hs100 := (le_max_left ((100 : ℝ) ^ 4) S₁).trans hs
  have hs1 := (le_max_right ((100 : ℝ) ^ 4) S₁).trans hs
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 100 ^ 4) hs100
  have hlow := (window_card_comparable s hs100).1
  have hL : (0 : ℝ) < (Windows.admissible (1 / s)).ncard :=
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 20) (Real.rpow_pos_of_pos hs0 _)).trans_le hlow
  have hr := (retainedWindow_relative_loss s hs100 m hm hms).2
  have hsmall := hS₁ s hs1
  have hratio : (1 / 2 : ℝ) ≤ ((retainedWindow m (1 / s)).card : ℝ) /
      (Windows.admissible (1 / s)).ncard := by linarith
  have hhalf := (le_div_iff₀ hL).mp hratio
  linarith

theorem largest_width_at_least_half (s : ℝ) (hs : (40 : ℝ) ^ 4 ≤ s) :
    (1 / s) / 2 ≤ Windows.largestAdmissibleWidth (1 / s) := by
  have he := Windows.uniform_window_estimates_reciprocal s hs
  have hn := Nat.sInf_mem he.nonempty
  have hnu := (window_indices_comparable s hs _ hn).2
  have hn0 : (0 : ℝ) < (sInf (Windows.admissible (1 / s)) : ℕ) := by
    exact_mod_cast (show 0 < (sInf (Windows.admissible (1 / s)) : ℕ) by have := hn.1; omega)
  have h := one_div_le_one_div_of_le hn0 hnu
  simpa only [Windows.largestAdmissibleWidth, div_div, mul_comm] using h

/-- The demand scale follows from the actual window maximum width and the natural width cap. -/
theorem natural_row_demand_bound (s : ℝ) (hs : (40 : ℝ) ^ 4 ≤ s)
    (W reserve C : ℝ) (hr : 0 ≤ reserve) (hWr : reserve ≤ W)
    (hcap : W ≤ C * (1 / s) ^ (4 / 5 : ℝ)) :
    (Geometry.rowDemand W reserve (Windows.largestAdmissibleWidth (1 / s)) : ℝ) ≤
      2 * C * s ^ (1 / 5 : ℝ) := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 40 ^ 4) hs
  have hd := Geometry.row_demand_upper_bound (show 0 < 1 / s by positivity)
    hr (sub_nonneg.mpr hWr) (largest_width_at_least_half s hs)
  have hpow : (1 / s) ^ (4 / 5 : ℝ) * s = s ^ (1 / 5 : ℝ) := by
    calc
      _ = s / s ^ (4 / 5 : ℝ) := by
        rw [Real.div_rpow zero_le_one hs0.le, Real.one_rpow]
        ring
      _ = s ^ (1 : ℝ) / s ^ (4 / 5 : ℝ) := by rw [Real.rpow_one]
      _ = s ^ ((1 : ℝ) - 4 / 5) := (Real.rpow_sub hs0 _ _).symm
      _ = _ := by norm_num
  have hmul := mul_le_mul_of_nonneg_right hcap hs0.le
  have heq : 2 * W / (1 / s) = 2 * W * s := by field_simp
  rw [heq] at hd
  rw [mul_assoc, hpow] at hmul
  linarith

noncomputable def quotaAtLengths (demand length total before : ℕ) (shift : ℝ) : ℤ :=
  ⌊(demand : ℝ) * ((before + length : ℕ) : ℝ) / total + shift⌋ -
    ⌊(demand : ℝ) * (before : ℝ) / total + shift⌋

theorem quotaAtLengths_le (demand length total before : ℕ) (shift : ℝ) :
    (quotaAtLengths demand length total before shift : ℝ) ≤
      (demand : ℝ) * (length : ℝ) / total + 1 := by
  have hu := Int.floor_le ((demand : ℝ) * ((before + length : ℕ) : ℝ) / total + shift)
  have hl := Int.lt_floor_add_one ((demand : ℝ) * (before : ℝ) / total + shift)
  unfold quotaAtLengths
  push_cast at hu ⊢
  have heq : (demand : ℝ) * ((before : ℝ) + length) / total =
      (demand : ℝ) * (before : ℝ) / total + (demand : ℝ) * (length : ℝ) / total := by ring
  linarith

theorem quotaAtLengths_scale_bound (s K : ℝ) (hs : 1 ≤ s) (hK : 0 ≤ K)
    (demand length total before : ℕ) (shift : ℝ)
    (hd : (demand : ℝ) ≤ K * s ^ (1 / 5 : ℝ))
    (hl : (length : ℝ) ≤ 2 * s ^ (13 / 20 : ℝ))
    (ht : (1 / 40 : ℝ) * s ^ (3 / 4 : ℝ) ≤ (total : ℝ)) :
    (quotaAtLengths demand length total before shift : ℝ) ≤
      (80 * K + 1) * s ^ (1 / 10 : ℝ) := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have ht0 : (0 : ℝ) < total :=
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 40) (Real.rpow_pos_of_pos hs0 _)).trans_le ht
  have hprod1 : s ^ (1 / 5 : ℝ) * s ^ (13 / 20 : ℝ) = s ^ (17 / 20 : ℝ) := by
    rw [← Real.rpow_add hs0]
    norm_num
  have hprod2 : s ^ (3 / 4 : ℝ) * s ^ (1 / 10 : ℝ) = s ^ (17 / 20 : ℝ) := by
    rw [← Real.rpow_add hs0]
    norm_num
  have hnumer := mul_le_mul hd hl (Nat.cast_nonneg length)
    (mul_nonneg hK (Real.rpow_nonneg hs0.le _))
  have hdenom := mul_le_mul_of_nonneg_right ht
    (mul_nonneg (show 0 ≤ 80 * K by positivity) (Real.rpow_nonneg hs0.le (1 / 10 : ℝ)))
  have hratio : (demand : ℝ) * (length : ℝ) / total ≤ 80 * K * s ^ (1 / 10 : ℝ) := by
    apply (div_le_iff₀ ht0).mpr
    nlinarith [hprod1, hprod2]
  have hp1 := Real.one_le_rpow hs (show (0 : ℝ) ≤ 1 / 10 by norm_num)
  have hquota := quotaAtLengths_le demand length total before shift
  nlinarith

/-- The `O(s^(1/10))` quota bound for the actual complete bins and actual row demand. -/
theorem eventually_job_quota_bound :
    ∃ S₀ : ℝ, ∀ s : ℝ, S₀ ≤ s → ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ s →
      ∀ W reserve C : ℝ, 0 ≤ C → 0 ≤ reserve → reserve ≤ W →
        W ≤ C * (1 / s) ^ (4 / 5 : ℝ) →
        ∀ b ∈ completeBins m (1 / s), ∀ before : ℕ, ∀ shift : ℝ,
          (quotaAtLengths
            (Geometry.rowDemand W reserve (Windows.largestAdmissibleWidth (1 / s)))
            (binLength (binStart m b)) (retainedWindow m (1 / s)).card before shift : ℝ) ≤
              (160 * C + 1) * s ^ (1 / 10 : ℝ) := by
  obtain ⟨S₁, hS₁⟩ := eventually_retainedWindow_card_lower
  refine ⟨max ((100 : ℝ) ^ 4) S₁, ?_⟩
  intro s hs m hm hms W reserve C hC hr hWr hcap b hb before shift
  have hs100 := (le_max_left ((100 : ℝ) ^ 4) S₁).trans hs
  have hs1 := (le_max_right ((100 : ℝ) ^ 4) S₁).trans hs
  have hs40 : (40 : ℝ) ^ 4 ≤ s := (show (40 : ℝ) ^ 4 ≤ 100 ^ 4 by norm_num).trans hs100
  have hsone : 1 ≤ s := (show (1 : ℝ) ≤ 100 ^ 4 by norm_num).trans hs100
  have hs0 : 0 ≤ s := by linarith
  have he := Windows.uniform_window_estimates_reciprocal s hs40
  have hbwin := complete_bin_start_in_window m hm (1 / s) he.nonempty he.finite b hb
  have hbupper := (window_indices_comparable s hs40 _ hbwin).2
  have hlength := binLength_bound s hs0 (binStart m b) hbupper
  have hdemand := natural_row_demand_bound s hs40 W reserve C hr hWr hcap
  have htotal := hS₁ s hs1 m hm hms
  have hquota := quotaAtLengths_scale_bound s (2 * C) hsone (by positivity)
    (Geometry.rowDemand W reserve (Windows.largestAdmissibleWidth (1 / s)))
    (binLength (binStart m b)) (retainedWindow m (1 / s)).card before shift
    hdemand hlength htotal
  convert hquota using 1
  ring

end TailPacking.Bins
