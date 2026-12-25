import ProofFormalization.Windows

/-!
# Quantitative bounds for the admissible window

We write the reciprocal row height as `t ^ 4`.  Since `p = 5 / 4`, this
turns the leading window scale into `t ^ 3` and its error into `t ^ 2`.
All bounds below concern the exact admissible set from `Windows.lean`.
-/

namespace TailPacking.Windows

open Set

theorem rpow_neg_five_fourths {x : ℝ} (hx : 0 < x) :
    x ^ (-(5 / 4 : ℝ)) = 1 / (x * x ^ (1 / 4 : ℝ)) := by
  rw [Real.rpow_neg hx.le]
  have h : x ^ (5 / 4 : ℝ) = x * x ^ (1 / 4 : ℝ) := by
    rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add hx, Real.rpow_one]
  rw [h]
  simp only [one_div]

theorem fourth_root_fourth_power {t : ℝ} (ht : 0 ≤ t) :
    (t ^ 4) ^ (1 / 4 : ℝ) = t := by
  rw [← Real.rpow_natCast_mul ht]
  norm_num

private theorem windowFunction_le_iff {a x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    windowFunction a x ≤ 1 / s ↔
      a * s * (x + 1) ≤ x * x ^ (1 / 4 : ℝ) * (x + 1 - s) := by
  have hu : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx _
  have hx1 : 0 < x + 1 := by linarith
  rw [windowFunction, rpow_neg_five_fourths hx, ← div_eq_mul_one_div,
    div_add_div _ _ hx1.ne' (mul_pos hx hu).ne',
    div_le_div_iff₀ (mul_pos hx1 (mul_pos hx hu)) hs]
  constructor <;> intro h <;> nlinarith

private theorem le_windowFunction_iff {a x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    1 / s ≤ windowFunction a x ↔
      x * x ^ (1 / 4 : ℝ) * (x + 1 - s) ≤ a * s * (x + 1) := by
  have hu : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx _
  have hx1 : 0 < x + 1 := by linarith
  rw [windowFunction, rpow_neg_five_fourths hx, ← div_eq_mul_one_div,
    div_add_div _ _ hx1.ne' (mul_pos hx hu).ne',
    div_le_div_iff₀ hs (mul_pos hx1 (mul_pos hx hu))]
  constructor <;> intro h <;> nlinarith

private theorem window_upper_comparison {t a x : ℝ} (ht : 2 ≤ t)
    (ha : 0 ≤ a) (ha2 : a ≤ 2) (hx : t ^ 4 + a * t ^ 3 ≤ x) :
    windowFunction a x ≤ 1 / t ^ 4 := by
  have ht0 : 0 < t := by linarith
  have hs : 0 < t ^ 4 := pow_pos ht0 _
  have hxs : t ^ 4 ≤ x := by nlinarith [mul_nonneg ha (pow_nonneg ht0.le 3)]
  have hx0 : 0 < x := hs.trans_le hxs
  have hu : t ≤ x ^ (1 / 4 : ℝ) := by
    simpa only [fourth_root_fourth_power ht0.le] using
      Real.rpow_le_rpow (pow_nonneg ht0.le 4) hxs (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  have hgap : 0 ≤ x + 1 - t ^ 4 := by linarith
  have h1 := mul_le_mul_of_nonneg_right hu hgap
  have h2 := mul_le_mul_of_nonneg_left hx ht0.le
  have h3 : a * t ^ 4 + t ≤ x ^ (1 / 4 : ℝ) * (x + 1 - t ^ 4) := by
    nlinarith [h1, h2]
  have h4 := mul_le_mul_of_nonneg_left h3 hx0.le
  have h5 : a * t ^ 4 ≤ x * t := by
    have hta : a ≤ t := ha2.trans ht
    have h6 := mul_le_mul_of_nonneg_right hta (pow_nonneg ht0.le 4)
    have h7 := mul_le_mul_of_nonneg_right hxs ht0.le
    nlinarith
  apply (windowFunction_le_iff hx0 hs).mpr
  nlinarith [h4, h5]

private theorem window_lower_comparison {t a x : ℝ} (ht : 2 ≤ t)
    (ha : 0 ≤ a) (ha2 : a ≤ 2) (hxs : t ^ 4 ≤ x)
    (hx : x ≤ t ^ 4 + a * t ^ 3 - 2 * t ^ 2) :
    1 / t ^ 4 ≤ windowFunction a x := by
  have ht0 : 0 < t := by linarith
  have hs : 0 < t ^ 4 := pow_pos ht0 _
  have hx0 : 0 < x := hs.trans_le hxs
  have hxp : x ≤ (t + 1) ^ 4 := by
    have h := mul_le_mul_of_nonneg_right ha2 (pow_nonneg ht0.le 3)
    nlinarith [pow_nonneg ht0.le 3, sq_nonneg t]
  have hu : x ^ (1 / 4 : ℝ) ≤ t + 1 := by
    simpa only [fourth_root_fourth_power (show 0 ≤ t + 1 by linarith)] using
      Real.rpow_le_rpow hx0.le hxp (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  have hgap : 0 ≤ x + 1 - t ^ 4 := by linarith
  have h1 := mul_le_mul_of_nonneg_right hu hgap
  have h2 := mul_le_mul_of_nonneg_left hx (show 0 ≤ t + 1 by linarith)
  have hpoly : (t + 1) * (a * t ^ 3 - 2 * t ^ 2 + 1) ≤ a * t ^ 4 := by
    have h3 := mul_nonneg (show 0 ≤ 2 - a by linarith) (pow_nonneg ht0.le 3)
    nlinarith [sq_nonneg (t - 1)]
  have h3 : x ^ (1 / 4 : ℝ) * (x + 1 - t ^ 4) ≤ a * t ^ 4 := by
    nlinarith [h1, h2, hpoly]
  have h4 := mul_le_mul_of_nonneg_left h3 hx0.le
  have h5 : 0 ≤ a * t ^ 4 := mul_nonneg ha (pow_nonneg ht0.le 4)
  apply (le_windowFunction_iff hx0 hs).mpr
  nlinarith [h4, h5]

theorem window_function_bracket (t a : ℝ) (ht : 2 ≤ t) (ha1 : 1 ≤ a) (ha2 : a ≤ 2) :
    1 / t ^ 4 ≤ windowFunction a (t ^ 4 + a * t ^ 3 - 2 * t ^ 2) ∧
      windowFunction a (t ^ 4 + a * t ^ 3) ≤ 1 / t ^ 4 := by
  have ht0 : 0 ≤ t := by linarith
  have has : t ^ 4 ≤ t ^ 4 + a * t ^ 3 - 2 * t ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right ha1 ht0
    have h2 := mul_nonneg (show 0 ≤ a * t - 2 by nlinarith [h1]) (sq_nonneg t)
    nlinarith
  exact ⟨window_lower_comparison ht (by linarith) ha2 has le_rfl,
    window_upper_comparison ht (by linarith) ha2 le_rfl⟩

/-- Outer bounds for every admissible integer, with completely explicit error. -/
theorem admissible_outer_bounds (t : ℝ) (ht : 2 ≤ t) (n : ℕ)
    (hn : n ∈ admissible (1 / t ^ 4)) :
    t ^ 4 + t ^ 3 - 2 * t ^ 2 ≤ (n : ℝ) ∧
      (n : ℝ) ≤ t ^ 4 + (11 / 10 : ℝ) * t ^ 3 := by
  have ht0 : 0 < t := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := hn.1; omega)
  have hl : 0 < t ^ 4 + t ^ 3 - 2 * t ^ 2 := by
    have h := mul_nonneg (show 0 ≤ t - 2 by linarith) (sq_nonneg t)
    nlinarith [pow_pos ht0 4]
  have hu : 0 < t ^ 4 + (11 / 10 : ℝ) * t ^ 3 := by positivity
  constructor
  · by_contra h
    have hlt := windowFunction_strictAntiOn (a := 1) (by norm_num) hn0 hl (lt_of_not_ge h)
    have hb := (window_function_bracket t 1 ht le_rfl (by norm_num)).1
    norm_num only [one_mul] at hb hlt
    exact (not_lt_of_ge (hn.2.1.trans hb)) hlt
  · by_contra h
    have hlt := windowFunction_strictAntiOn (a := 11 / 10) (by norm_num) hu hn0
      (lt_of_not_ge h)
    have hb := (window_function_bracket t (11 / 10) ht (by norm_num) (by norm_num)).2
    exact (not_lt_of_ge (hb.trans hn.2.2)) hlt

/-- Every integer in the smaller explicit interval is admissible. -/
theorem admissible_of_inner_bounds (t : ℝ) (ht : 2 ≤ t) (n : ℕ)
    (hl : t ^ 4 + t ^ 3 ≤ (n : ℝ))
    (hu : (n : ℝ) ≤ t ^ 4 + (11 / 10 : ℝ) * t ^ 3 - 2 * t ^ 2) :
    n ∈ admissible (1 / t ^ 4) := by
  have ht0 : 0 < t := by linarith
  have hns : t ^ 4 ≤ (n : ℝ) := by nlinarith [pow_nonneg ht0.le 3]
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := (pow_pos ht0 4).trans_le hns
    exact_mod_cast this
  refine ⟨by omega, ?_, ?_⟩
  · exact window_upper_comparison ht (a := 1) (by norm_num) (by norm_num) (by simpa using hl)
  · exact window_lower_comparison ht (by norm_num) (by norm_num) hns hu

private theorem integer_interval_count (l r : ℝ) (hl : 0 ≤ l) (hlr : l + 1 ≤ r) :
    r - l - 1 ≤ ((Finset.Icc ⌈l⌉₊ ⌊r⌋₊).card : ℝ) ∧
      ((Finset.Icc ⌈l⌉₊ ⌊r⌋₊).card : ℝ) ≤ r - l + 1 := by
  have hceil := Nat.ceil_lt_add_one hl
  have hceil' := Nat.le_ceil l
  have hr : 0 ≤ r := by linarith
  have hfloor := Nat.floor_le hr
  have hfloor' := Nat.lt_floor_add_one r
  have hcf : ⌈l⌉₊ ≤ ⌊r⌋₊ := Nat.le_floor (by linarith : (⌈l⌉₊ : ℝ) ≤ r)
  rw [Nat.card_Icc, Nat.cast_sub (by omega : ⌈l⌉₊ ≤ ⌊r⌋₊ + 1), Nat.cast_add, Nat.cast_one]
  constructor <;> linarith

private theorem large_window_room (t : ℝ) (ht : 40 ≤ t) :
    t ^ 4 + t ^ 3 + 1 ≤ t ^ 4 + (11 / 10 : ℝ) * t ^ 3 - 2 * t ^ 2 := by
  have ht0 : 0 ≤ t := by linarith
  have h := mul_nonneg (show 0 ≤ t - 40 by linarith) (sq_nonneg t)
  nlinarith [sq_nonneg (t - 1)]

/-- No integer or empty-window exception remains once `t ≥ 40`. -/
theorem admissible_nonempty_large (t : ℝ) (ht : 40 ≤ t) :
    (admissible (1 / t ^ 4)).Nonempty := by
  have ht0 : 0 ≤ t := by linarith
  refine ⟨⌈t ^ 4 + t ^ 3⌉₊, admissible_of_inner_bounds t (by linarith) _
    (Nat.le_ceil _) ?_⟩
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ t ^ 4 + t ^ 3 by positivity)
  exact hceil.le.trans (large_window_room t ht)

/-- The full leading coefficient `D = 1/10`, with an explicit `O(t² + 1)` error. -/
theorem admissible_card_error (t : ℝ) (ht : 40 ≤ t) :
    |((admissible (1 / t ^ 4)).ncard : ℝ) - (1 / 10 : ℝ) * t ^ 3| ≤
      2 * t ^ 2 + 1 := by
  classical
  have ht0 : 0 < t := by linarith
  have hf := admissible_finite (show 0 < 1 / t ^ 4 by positivity)
  let li := t ^ 4 + t ^ 3
  let ri := t ^ 4 + (11 / 10 : ℝ) * t ^ 3 - 2 * t ^ 2
  let lo := t ^ 4 + t ^ 3 - 2 * t ^ 2
  let ro := t ^ 4 + (11 / 10 : ℝ) * t ^ 3
  have hli : 0 ≤ li := by dsimp [li]; positivity
  have hir : li + 1 ≤ ri := large_window_room t ht
  have hlo : 0 ≤ lo := by
    dsimp [lo]
    have h := mul_nonneg (show 0 ≤ t - 2 by linarith) (sq_nonneg t)
    nlinarith [pow_nonneg ht0.le 4]
  have hor : lo + 1 ≤ ro := by dsimp [lo, ro, li, ri] at *; nlinarith [sq_nonneg t]
  have hri : 0 ≤ ri := by linarith
  have hsubi : (↑(Finset.Icc ⌈li⌉₊ ⌊ri⌋₊) : Set ℕ) ⊆ admissible (1 / t ^ 4) := by
    intro n hn
    change n ∈ Finset.Icc ⌈li⌉₊ ⌊ri⌋₊ at hn
    have hn' := Finset.mem_Icc.mp hn
    apply admissible_of_inner_bounds t (by linarith) n
    · exact (Nat.le_ceil li).trans (by exact_mod_cast hn'.1)
    · exact (show (n : ℝ) ≤ (⌊ri⌋₊ : ℝ) by exact_mod_cast hn'.2).trans (Nat.floor_le hri)
  have hsubo : admissible (1 / t ^ 4) ⊆ (↑(Finset.Icc ⌈lo⌉₊ ⌊ro⌋₊) : Set ℕ) := by
    intro n hn
    obtain ⟨hl, hu⟩ := admissible_outer_bounds t (by linarith) n hn
    exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hl, Nat.le_floor hu⟩
  have hci := Set.ncard_le_ncard hsubi hf
  have hco := Set.ncard_le_ncard hsubo (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hci hco
  have hci' : ((Finset.Icc ⌈li⌉₊ ⌊ri⌋₊).card : ℝ) ≤
      ((admissible (1 / t ^ 4)).ncard : ℝ) := by exact_mod_cast hci
  have hco' : ((admissible (1 / t ^ 4)).ncard : ℝ) ≤
      ((Finset.Icc ⌈lo⌉₊ ⌊ro⌋₊).card : ℝ) := by exact_mod_cast hco
  obtain ⟨hcil, _⟩ := integer_interval_count li ri hli hir
  obtain ⟨_, hcou⟩ := integer_interval_count lo ro hlo hor
  dsimp [li, ri] at hcil
  dsimp [lo, ro] at hcou
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The least admissible index differs from reciprocal height by at most `2 t³`. -/
theorem admissible_min_error (t : ℝ) (ht : 40 ≤ t) :
    |((sInf (admissible (1 / t ^ 4)) : ℕ) : ℝ) - t ^ 4| ≤ 2 * t ^ 3 := by
  have hn := Nat.sInf_mem (admissible_nonempty_large t ht)
  obtain ⟨hl, hu⟩ := admissible_outer_bounds t (by linarith) _ hn
  have h := mul_nonneg (show 0 ≤ t - 2 by linarith) (sq_nonneg t)
  have hpow : 0 ≤ t ^ 3 := by positivity
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Every admissible brick has the required width margin, with constant `1/8`. -/
theorem admissible_width_bounds (t : ℝ) (ht : 40 ≤ t) (n : ℕ)
    (hn : n ∈ admissible (1 / t ^ 4)) :
    1 / t ^ 4 - 2 / t ^ 5 ≤ 1 / (n : ℝ) ∧
      1 / (n : ℝ) ≤ 1 / t ^ 4 - (1 / 8 : ℝ) / t ^ 5 := by
  have ht0 : 0 < t := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := hn.1; omega)
  have hs : 0 < t ^ 4 := pow_pos ht0 _
  have hfive : 0 < t ^ 5 := pow_pos ht0 _
  obtain ⟨hl, hu⟩ := admissible_outer_bounds t (by linarith) n hn
  have hxs : t ^ 4 ≤ (n : ℝ) := by
    have h := mul_nonneg (show 0 ≤ t - 2 by linarith) (sq_nonneg t)
    nlinarith
  have hgap : (n : ℝ) - t ^ 4 ≤ (11 / 10 : ℝ) * t ^ 3 := by linarith
  have hgap' := mul_le_mul_of_nonneg_left hgap ht0.le
  have hupper : t * ((n : ℝ) - t ^ 4) ≤ 2 * (n : ℝ) := by nlinarith
  have hhalf : (1 / 2 : ℝ) * t ^ 3 ≤ (n : ℝ) - t ^ 4 := by
    have h := mul_nonneg (show 0 ≤ t - 4 by linarith) (sq_nonneg t)
    nlinarith
  have hdouble : (n : ℝ) ≤ 2 * t ^ 4 := by
    have h := mul_nonneg (show 0 ≤ t - 11 / 10 by linarith) (pow_nonneg ht0.le 3)
    nlinarith
  have hhalf' := mul_le_mul_of_nonneg_left hhalf ht0.le
  have hlower : (n : ℝ) ≤ 8 * t * ((n : ℝ) - t ^ 4) := by nlinarith
  have hdiff : 1 / t ^ 4 - 1 / (n : ℝ) =
      ((n : ℝ) - t ^ 4) / (t ^ 4 * (n : ℝ)) := by
    field_simp
  have hdlo : (1 / 8 : ℝ) / t ^ 5 ≤ 1 / t ^ 4 - 1 / (n : ℝ) := by
    rw [hdiff, div_le_div_iff₀ hfive (mul_pos hs hn0)]
    have h := mul_le_mul_of_nonneg_left hlower hs.le
    nlinarith
  have hdhi : 1 / t ^ 4 - 1 / (n : ℝ) ≤ 2 / t ^ 5 := by
    rw [hdiff, div_le_div_iff₀ (mul_pos hs hn0) hfive]
    have h := mul_le_mul_of_nonneg_left hupper hs.le
    nlinarith
  exact ⟨by linarith, by linarith⟩

theorem admissible_width_range (t : ℝ) (ht : 40 ≤ t) (i j : ℕ)
    (hi : i ∈ admissible (1 / t ^ 4)) (hj : j ∈ admissible (1 / t ^ 4)) :
    |1 / (i : ℝ) - 1 / (j : ℝ)| ≤ 2 / t ^ 5 := by
  obtain ⟨hli, hui⟩ := admissible_width_bounds t ht i hi
  obtain ⟨hlj, huj⟩ := admissible_width_bounds t ht j hj
  have h : 0 ≤ (1 / 8 : ℝ) / t ^ 5 := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A quantitative version of every assertion in Lemma 2.1. -/
structure UniformWindowEstimates (H s : ℝ) : Prop where
  nonempty : (admissible H).Nonempty
  finite : (admissible H).Finite
  min_error : |((sInf (admissible H) : ℕ) : ℝ) - s| ≤ 2 * s ^ (3 / 4 : ℝ)
  card_error : |((admissible H).ncard : ℝ) - (1 / 10 : ℝ) * s ^ (3 / 4 : ℝ)| ≤
    2 * s ^ (1 / 2 : ℝ) + 1
  width_bounds : ∀ n : ℕ, n ∈ admissible H →
    (1 - 2 * H ^ (1 / 4 : ℝ)) * H ≤ 1 / (n : ℝ) ∧
      1 / (n : ℝ) ≤ H - (1 / 8 : ℝ) * H ^ (5 / 4 : ℝ)
  width_range : ∀ i j : ℕ, i ∈ admissible H → j ∈ admissible H →
    |1 / (i : ℝ) - 1 / (j : ℝ)| ≤ 2 * H ^ (5 / 4 : ℝ)

/-- Uniform estimates in the reciprocal-height variable, with threshold `40⁴`. -/
theorem uniform_window_estimates_reciprocal (s : ℝ) (hs : (40 : ℝ) ^ 4 ≤ s) :
    UniformWindowEstimates (1 / s) s := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 40 ^ 4) hs
  let t := s ^ (1 / 4 : ℝ)
  have ht : 40 ≤ t := by
    have h := Real.rpow_le_rpow (show (0 : ℝ) ≤ 40 ^ 4 by norm_num) hs
      (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    simpa only [fourth_root_fourth_power (show (0 : ℝ) ≤ 40 by norm_num)] using h
  have htp (k : ℕ) : t ^ k = s ^ ((k : ℝ) / 4) := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast hs0.le]
    congr 1
    ring
  have ht4 : t ^ 4 = s := by rw [htp]; norm_num
  have ht3 : t ^ 3 = s ^ (3 / 4 : ℝ) := htp 3
  have ht2 : t ^ 2 = s ^ (1 / 2 : ℝ) := by rw [htp]; norm_num
  have hrec : 1 / t ^ 5 = (1 / s) ^ (5 / 4 : ℝ) := by
    rw [htp, Real.div_rpow zero_le_one hs0.le]
    norm_num
  have htwo : 2 / t ^ 5 = 2 * (1 / s) ^ (5 / 4 : ℝ) := by
    rw [div_eq_mul_one_div, hrec]
  have heighth : (1 / 8 : ℝ) / t ^ 5 = (1 / 8 : ℝ) * (1 / s) ^ (5 / 4 : ℝ) := by
    rw [div_eq_mul_one_div, hrec]
  have hH : 0 < 1 / s := by positivity
  have hprod : (1 / s) ^ (1 / 4 : ℝ) * (1 / s) = (1 / s) ^ (5 / 4 : ℝ) := by
    calc
      _ = (1 / s) ^ (1 / 4 : ℝ) * (1 / s) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (1 / s) ^ ((1 / 4 : ℝ) + 1) := (Real.rpow_add hH _ _).symm
      _ = _ := by norm_num
  refine ⟨?_, admissible_finite hH, ?_, ?_, ?_, ?_⟩
  · simpa only [ht4] using admissible_nonempty_large t ht
  · simpa only [ht4, ht3] using admissible_min_error t ht
  · simpa only [ht4, ht3, ht2] using admissible_card_error t ht
  · intro n hn
    have h := admissible_width_bounds t ht n (by simpa only [ht4] using hn)
    rw [ht4, htwo, heighth] at h
    exact ⟨by nlinarith [h.1, hprod], h.2⟩
  · intro i j hi hj
    simpa only [ht4, htwo] using admissible_width_range t ht i j
      (by simpa only [ht4] using hi) (by simpa only [ht4] using hj)

/-- The original small-height formulation: one fixed threshold works uniformly. -/
theorem uniform_window_estimates (H : ℝ) (hH : 0 < H)
    (hsmall : H ≤ 1 / (40 : ℝ) ^ 4) : UniformWindowEstimates H (1 / H) := by
  have hs : (40 : ℝ) ^ 4 ≤ 1 / H := by
    apply (le_div_iff₀ hH).mpr
    have h := (le_div_iff₀ (by norm_num : (0 : ℝ) < 40 ^ 4)).mp hsmall
    nlinarith
  simpa only [one_div_one_div] using uniform_window_estimates_reciprocal (1 / H) hs

noncomputable def largestAdmissibleWidth (H : ℝ) : ℝ :=
  1 / ((sInf (admissible H) : ℕ) : ℝ)

noncomputable def smallestAdmissibleWidth (H : ℝ) : ℝ :=
  1 / ((sSup (admissible H) : ℕ) : ℝ)

/-- The extrema in equation (2.4), including their order and the width-range bound. -/
theorem admissible_extreme_widths (H : ℝ) (hH : 0 < H)
    (hsmall : H ≤ 1 / (40 : ℝ) ^ 4) :
    (1 - 2 * H ^ (1 / 4 : ℝ)) * H ≤ smallestAdmissibleWidth H ∧
      smallestAdmissibleWidth H ≤ largestAdmissibleWidth H ∧
      largestAdmissibleWidth H ≤ H - (1 / 8 : ℝ) * H ^ (5 / 4 : ℝ) ∧
      largestAdmissibleWidth H - smallestAdmissibleWidth H ≤ 2 * H ^ (5 / 4 : ℝ) := by
  have he := uniform_window_estimates H hH hsmall
  have hmin := Nat.sInf_mem he.nonempty
  have hmax := he.nonempty.csSup_mem he.finite
  have hminpos : (0 : ℝ) < (sInf (admissible H) : ℕ) := by
    exact_mod_cast (show 0 < (sInf (admissible H) : ℕ) by have := hmin.1; omega)
  have hord : ((sInf (admissible H) : ℕ) : ℝ) ≤ (sSup (admissible H) : ℕ) := by
    exact_mod_cast Nat.sInf_le hmax
  refine ⟨(he.width_bounds _ hmax).1, ?_, (he.width_bounds _ hmin).2, ?_⟩
  · exact one_div_le_one_div_of_le hminpos hord
  · exact (abs_le.mp (he.width_range _ _ hmin hmax)).2

end TailPacking.Windows
