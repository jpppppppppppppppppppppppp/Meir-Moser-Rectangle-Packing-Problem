import ProofFormalization.SourceBounds
import ProofFormalization.Geometry

/-!
# Deterministic separation of creation, revelation and activation times

The estimates use the actual admissible windows. They apply to every history;
no successful future event is made a hypothesis of a probability law.
-/

namespace TailPacking.CausalBounds

open Set Filter

theorem eventually_activation_height_product :
    ∃ j₀ : ℕ, 1 ≤ j₀ ∧ ∀ j : ℕ, j₀ ≤ j → ∀ H : ℝ,
      H ≤ Windows.windowFunction (11 / 10) j → (j : ℝ) * H ≤ 11 / 10 := by
  have hz := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
    tendsto_natCast_atTop_atTop
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp
    (hz.eventually_lt_const (show (0 : ℝ) < 1 / 20 by norm_num))
  refine ⟨max 1 j₀, le_max_left _ _, ?_⟩
  intro j hj H hH
  have hj1 : 1 ≤ j := (le_max_left _ _).trans hj
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hsmall := hj₀ j ((le_max_right _ _).trans hj)
  change (j : ℝ) ^ (-(1 / 4 : ℝ)) < 1 / 20 at hsmall
  have hupper := hH.trans (Sources.windowFunction_upper_explicit j hj1)
  have hmul := (le_div_iff₀ hjpos).mp hupper
  nlinarith

/-- The main-row sampling formula has the same activation bound as an
inherited row, without requiring its first member to be the window minimum. -/
theorem main_height_le_windowFunction (j : ℕ) (U : ℝ) (hU : U ≤ 11 / 10) :
    1 / ((j : ℝ) + 1) + U * (j : ℝ) ^ (-(5 / 4 : ℝ)) ≤
      Windows.windowFunction (11 / 10) j := by
  unfold Windows.windowFunction
  exact add_le_add_right (mul_le_mul_of_nonneg_right hU (Real.rpow_nonneg (Nat.cast_nonneg j) _)) _

theorem endpoint_child_created_early {j N : ℕ} {H h : ℝ}
    (hN : N ∈ Windows.admissible h)
    (hchild : h ≤ (2 / 3 : ℝ) * (1 + Geometry.eta) * H)
    (hparent : (j : ℝ) * H ≤ 11 / 10) :
    (j : ℝ) ≤ (3 / 4 : ℝ) * N := by
  have hnpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by have := hN.1; omega)
  have hlower := (Sources.windowFunction_one_lower N hN.1).trans hN.2.1
  have hmul := (div_le_iff₀ hnpos).mp hlower
  have hchildmul := mul_le_mul_of_nonneg_left hchild (Nat.cast_nonneg j)
  have hparentmul := mul_le_mul_of_nonneg_left hparent
    (show 0 ≤ (2 / 3 : ℝ) * (1 + Geometry.eta) by norm_num [Geometry.eta])
  have hjh : (j : ℝ) * h ≤ (737 / 1000 : ℝ) := by
    norm_num [Geometry.eta] at hchildmul hparentmul
    nlinarith
  have hNmul := mul_le_mul_of_nonneg_left hjh (Nat.cast_nonneg N)
  have hjmul := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg j)
  nlinarith

theorem principal_source_upper {i N : ℕ} {g : ℝ}
    (hi : 1 ≤ i) (hN : N ∈ Windows.admissible g)
    (hprofile : (i : ℝ) ^ (-(5 / 4 : ℝ)) ≤ g ∧
      g ≤ (11 / 10 : ℝ) * (i : ℝ) ^ (-(5 / 4 : ℝ))) :
    (i : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) := by
  have hnpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by have := hN.1; omega)
  have hsource := (Sources.source_support i N hi g hN hprofile.1 hprofile.2).2
  have hlower := Sources.windowFunction_one_lower N hN.1
  have hratio : (11 / 10 : ℝ) / Windows.windowFunction 1 N ≤ (11 / 10 : ℝ) * N := by
    have hinv := one_div_le_one_div_of_le (one_div_pos.mpr hnpos) hlower
    simp only [one_div_one_div] at hinv
    have h := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 11 / 10)
    simpa only [mul_one_div] using h
  have hpositive : 0 < Windows.windowFunction 1 N := (one_div_pos.mpr hnpos).trans_le hlower
  have hpower := Real.rpow_le_rpow (div_nonneg (by norm_num) hpositive.le)
    hratio (show (0 : ℝ) ≤ 4 / 5 by norm_num)
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg N)] at hpower
  exact hsource.trans hpower

theorem eventually_principal_created_early :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ i j : ℕ, j ≤ i → 1 ≤ i →
      ∀ g : ℝ, N ∈ Windows.admissible g →
      ((i : ℝ) ^ (-(5 / 4 : ℝ)) ≤ g ∧
        g ≤ (11 / 10 : ℝ) * (i : ℝ) ^ (-(5 / 4 : ℝ))) →
      (j : ℝ) ≤ (3 / 4 : ℝ) * N := by
  have hz := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 5 by norm_num)).comp
    tendsto_natCast_atTop_atTop).const_mul ((11 / 10 : ℝ) ^ (4 / 5 : ℝ))
  simp only [mul_zero] at hz
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hz.eventually_lt_const (show (0 : ℝ) < 3 / 4 by norm_num))
  refine ⟨max 1 N₀, le_max_left _ _, ?_⟩
  intro N hN i j hji hi g hNg hprofile
  have hnpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by have := hNg.1; omega)
  have hsmall := hN₀ N ((le_max_right _ _).trans hN)
  change (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ)) < 3 / 4 at hsmall
  have hscale := mul_le_mul_of_nonneg_right hsmall.le (Nat.cast_nonneg N)
  have hpowers : (N : ℝ) ^ (-(1 / 5 : ℝ)) * N = (N : ℝ) ^ (4 / 5 : ℝ) := by
    have h := Real.rpow_add hnpos (-(1 / 5 : ℝ)) 1
    norm_num at h
    exact h.symm
  have heq : (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ)) * N =
      (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) := by
    rw [mul_assoc, hpowers]
  rw [heq] at hscale
  exact (show (j : ℝ) ≤ i by exact_mod_cast hji).trans
    ((principal_source_upper hi hNg hprofile).trans hscale)

/-- A quantitative span estimate for two indices in the same actual window. -/
theorem admissible_index_span {H : ℝ} (hH : 0 < H)
    (hsmall : H ≤ 1 / (40 : ℝ) ^ 4) {i j : ℕ}
    (hi : i ∈ Windows.admissible H) (hj : j ∈ Windows.admissible H) :
    |(j : ℝ) - i| ≤ (i : ℝ) ^ (3 / 4 : ℝ) := by
  obtain ⟨t, ht, heq⟩ := Sources.small_height_fourth_parameter H hH hsmall
  have ht0 : 0 < t := by linarith
  rw [heq] at hi hj
  have hib := Windows.admissible_outer_bounds t (by linarith) i hi
  have hjb := Windows.admissible_outer_bounds t (by linarith) j hj
  have hspread : (11 / 10 : ℝ) * t ^ 3 - (t ^ 3 - 2 * t ^ 2) ≤ t ^ 3 := by
    nlinarith [mul_nonneg (show 0 ≤ (9 / 10 : ℝ) * t - 2 by linarith) (sq_nonneg t)]
  have ht4 : t ^ 4 ≤ (i : ℝ) := by
    nlinarith [mul_nonneg (show 0 ≤ t - 2 by linarith) (sq_nonneg t)]
  have hpower := Real.rpow_le_rpow (pow_nonneg ht0.le 4) ht4
    (show (0 : ℝ) ≤ 3 / 4 by norm_num)
  rw [← Real.rpow_natCast_mul ht0.le] at hpower
  norm_num at hpower
  apply abs_le.mpr
  constructor <;> linarith [hib.1, hib.2, hjb.1, hjb.2]

/-- The extra constant one pays for integer floors in all revelation times. -/
theorem eventually_sublinear_with_rounding (K r : ℝ) (hr : r < 1)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      K * (n : ℝ) ^ r + 1 < epsilon * n := by
  have hpower : Tendsto (fun x : ℝ => x ^ (r - 1)) atTop (nhds 0) := by
    simpa only [neg_sub] using (tendsto_rpow_neg_atTop (show 0 < 1 - r by linarith))
  have hinv := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 by norm_num)
  have ht := ((hpower.const_mul K).add hinv).comp tendsto_natCast_atTop_atTop
  simp only [mul_zero, add_zero] at ht
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (ht.eventually_lt_const hepsilon)
  refine ⟨max 1 n₀, le_max_left _ _, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsmall := hn₀ n ((le_max_right _ _).trans hn)
  change K * (n : ℝ) ^ (r - 1) + (n : ℝ) ^ (-1 : ℝ) < epsilon at hsmall
  have hmul := mul_lt_mul_of_pos_right hsmall hnpos
  have hpow : (n : ℝ) ^ (r - 1) * n = (n : ℝ) ^ r := by
    have h := Real.rpow_add hnpos (r - 1) 1
    simpa only [sub_add_cancel, Real.rpow_one] using h.symm
  have hinverse : (n : ℝ) ^ (-1 : ℝ) * n = 1 := by
    rw [Real.rpow_neg_one, inv_mul_cancel₀ hnpos.ne']
  rw [add_mul, mul_assoc, hpow, hinverse] at hmul
  exact hmul

noncomputable def revealTime (binStart : ℕ) : ℕ := ⌊(9 / 10 : ℝ) * binStart⌋₊

/-- Every complete bin starts at an admissible index, so this proves that
all its data are revealed before the earliest member of that job's window. -/
theorem eventually_window_revelation_before_members :
    ∃ i₀ : ℕ, 1 ≤ i₀ ∧ ∀ i : ℕ, i₀ ≤ i → ∀ H : ℝ,
      H ≤ 1 / (40 : ℝ) ^ 4 → i ∈ Windows.admissible H →
      ∀ b : ℕ, b ∈ Windows.admissible H → revealTime b < i := by
  obtain ⟨i₀, hi₀, hsmall⟩ := eventually_sublinear_with_rounding
    (9 / 10 : ℝ) (3 / 4 : ℝ) (by norm_num) (epsilon := 1 / 10) (by norm_num)
  refine ⟨i₀, hi₀, ?_⟩
  intro i hi H hHsmall hiH b hbH
  have hspan := (abs_le.mp (admissible_index_span (Jobs.eligible_height_pos hiH) hHsmall hiH hbH)).2
  have hsmall' := hsmall i hi
  have hfloor : (revealTime b : ℝ) ≤ (9 / 10 : ℝ) * b :=
    Nat.floor_le (by positivity)
  have hlt : (revealTime b : ℝ) < i := by nlinarith
  exact_mod_cast hlt

/-- This also applies to a partially intersecting bin. The creation bound
is evaluated at its actual intersection member, not assumed at its start. -/
theorem eventually_bin_pool_created_before_revelation :
    ∃ b₀ : ℕ, 1 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b → ∀ i creation : ℕ,
      i < b + Bins.binLength b → (creation : ℝ) ≤ (3 / 4 : ℝ) * i →
      creation < revealTime b := by
  obtain ⟨b₀, hb₀, hsmall⟩ := eventually_sublinear_with_rounding
    (3 / 4 : ℝ) (13 / 20 : ℝ) (by norm_num) (epsilon := 3 / 20) (by norm_num)
  refine ⟨b₀, hb₀, ?_⟩
  intro b hb i creation hi hc
  have hlength : (Bins.binLength b : ℝ) ≤ (b : ℝ) ^ (13 / 20 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg b) _)
  have hib : (i : ℝ) < (b : ℝ) + Bins.binLength b := by exact_mod_cast hi
  have hsmall' := hsmall b hb
  have hnext : ((creation + 1 : ℕ) : ℝ) ≤ (9 / 10 : ℝ) * b := by
    push_cast
    nlinarith
  have hfloor : creation + 1 ≤ revealTime b := Nat.le_floor hnext
  omega

/-- Exact integer separation for the nested source bands in Section 11.2. -/
theorem nested_band_time_separation {S : ℝ} (hS : 100 ≤ S)
    {creation b : ℕ} (hcreation : (creation : ℝ) ≤ (825 / 1000 : ℝ) * S)
    (hbin : (98 / 100 : ℝ) * S ≤ b) :
    creation < ⌊(85 / 100 : ℝ) * S⌋₊ ∧ ⌊(85 / 100 : ℝ) * S⌋₊ < revealTime b := by
  have hfirst : ((creation + 1 : ℕ) : ℝ) ≤ (85 / 100 : ℝ) * S := by
    push_cast
    nlinarith
  have hfirstNat := Nat.le_floor hfirst
  have hfloor := Nat.floor_le (show (0 : ℝ) ≤ (85 / 100 : ℝ) * S by positivity)
  have hsecond : ((⌊(85 / 100 : ℝ) * S⌋₊ + 1 : ℕ) : ℝ) ≤ (9 / 10 : ℝ) * b := by
    push_cast
    nlinarith
  have hsecondNat : ⌊(85 / 100 : ℝ) * S⌋₊ + 1 ≤ revealTime b := Nat.le_floor hsecond
  omega

end TailPacking.CausalBounds
