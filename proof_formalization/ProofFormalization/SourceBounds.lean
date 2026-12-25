import ProofFormalization.WindowAsymptotics
import ProofFormalization.Geometry
import ProofFormalization.MeasurableJobs
import ProofFormalization.BinWindows

/-!
# Source-position bounds for a fixed future target

The integer source sets below use the actual admissibility predicate.  Their
inverse intervals are computed exactly before any asymptotic simplification.
-/

namespace TailPacking.Sources

open Set

def eligibleSources (H : ℝ) (N : ℕ) : Set ℕ :=
  {i | 1 ≤ i ∧ N ∈ Windows.admissible (H - 1 / ((i : ℝ) + 1))}

theorem windowFunction_gap (N : ℕ) :
    Windows.windowFunction (11 / 10) N - Windows.windowFunction 1 N =
      (1 / 10 : ℝ) * (N : ℝ) ^ (-(5 / 4 : ℝ)) := by
  unfold Windows.windowFunction
  ring

theorem windowFunction_order (N : ℕ) :
    Windows.windowFunction 1 N ≤ Windows.windowFunction (11 / 10) N := by
  have h := Real.rpow_nonneg (Nat.cast_nonneg N) (-(5 / 4 : ℝ))
  have hg := windowFunction_gap N
  linarith

/-- The inverse interval in equation (9.8), with both endpoint inequalities retained. -/
theorem eligibleSources_inverse_interval (H : ℝ) (N i : ℕ)
    (hH : Windows.windowFunction (11 / 10) N < H) :
    i ∈ eligibleSources H N ↔
      1 ≤ i ∧ 1 ≤ N ∧
        1 / (H - Windows.windowFunction 1 N) - 1 ≤ (i : ℝ) ∧
        (i : ℝ) ≤ 1 / (H - Windows.windowFunction (11 / 10) N) - 1 := by
  have hB : 0 < H - Windows.windowFunction (11 / 10) N := by linarith
  have hA : 0 < H - Windows.windowFunction 1 N := by
    have h := windowFunction_order N
    linarith
  have hi1 : 0 < (i : ℝ) + 1 := by positivity
  simp only [eligibleSources, mem_setOf_eq, Windows.admissible]
  constructor
  · rintro ⟨hi, hN, hlow, hupp⟩
    refine ⟨hi, hN, ?_, ?_⟩
    · have hrec : 1 / ((i : ℝ) + 1) ≤ H - Windows.windowFunction 1 N := by linarith
      have hmul := (div_le_iff₀ hi1).mp hrec
      have hinv : 1 / (H - Windows.windowFunction 1 N) ≤ (i : ℝ) + 1 :=
        (div_le_iff₀ hA).mpr (by nlinarith)
      linarith
    · have hrec : H - Windows.windowFunction (11 / 10) N ≤ 1 / ((i : ℝ) + 1) := by linarith
      have hmul := (le_div_iff₀ hi1).mp hrec
      have hinv : (i : ℝ) + 1 ≤ 1 / (H - Windows.windowFunction (11 / 10) N) :=
        (le_div_iff₀ hB).mpr (by nlinarith)
      linarith
  · rintro ⟨hi, hN, hlow, hupp⟩
    refine ⟨hi, hN, ?_, ?_⟩
    · have hmul := (div_le_iff₀ hA).mp (show 1 / (H - Windows.windowFunction 1 N) ≤
          (i : ℝ) + 1 by linarith)
      have hrec : 1 / ((i : ℝ) + 1) ≤ H - Windows.windowFunction 1 N :=
        (div_le_iff₀ hi1).mpr (by nlinarith)
      linarith
    · have hmul := (le_div_iff₀ hB).mp (show (i : ℝ) + 1 ≤
          1 / (H - Windows.windowFunction (11 / 10) N) by linarith)
      have hrec : H - Windows.windowFunction (11 / 10) N ≤ 1 / ((i : ℝ) + 1) :=
        (le_div_iff₀ hi1).mpr (by nlinarith)
      linarith

private theorem ncard_le_real_interval_length (S : Set ℕ) (l r : ℝ)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hS : ∀ n ∈ S, l ≤ (n : ℝ) ∧ (n : ℝ) ≤ r) :
    S.Finite ∧ (S.ncard : ℝ) ≤ r - l + 1 := by
  classical
  have hr : 0 ≤ r := hl.trans hlr
  have hsub : S ⊆ (↑(Finset.Icc ⌈l⌉₊ ⌊r⌋₊) : Set ℕ) := by
    intro n hn
    obtain ⟨hnl, hnr⟩ := hS n hn
    exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hnl, Nat.le_floor hnr⟩
  have hf := (Finset.finite_toSet (Finset.Icc ⌈l⌉₊ ⌊r⌋₊)).subset hsub
  have hc := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hc
  have hcf : ⌈l⌉₊ ≤ ⌊r⌋₊ + 1 := by
    apply Nat.ceil_le.mpr
    have h := Nat.lt_floor_add_one r
    push_cast
    linarith
  have hcard : ((Finset.Icc ⌈l⌉₊ ⌊r⌋₊).card : ℝ) ≤ r - l + 1 := by
    rw [Nat.card_Icc, Nat.cast_sub hcf, Nat.cast_add, Nat.cast_one]
    have hc := Nat.le_ceil l
    have hfl := Nat.floor_le hr
    linarith
  exact ⟨hf, (show (S.ncard : ℝ) ≤ (Finset.Icc ⌈l⌉₊ ⌊r⌋₊).card by exact_mod_cast hc).trans hcard⟩

/-- Exact inverse-interval counting, including empty intervals and integer endpoints. -/
theorem eligibleSources_count_exact (H : ℝ) (N : ℕ) (hHone : H ≤ 1)
    (hH : Windows.windowFunction (11 / 10) N < H) :
    (eligibleSources H N).Finite ∧
      ((eligibleSources H N).ncard : ℝ) ≤
        ((1 / 10 : ℝ) * (N : ℝ) ^ (-(5 / 4 : ℝ))) /
          ((H - Windows.windowFunction 1 N) * (H - Windows.windowFunction (11 / 10) N)) + 1 := by
  let A := Windows.windowFunction 1 N
  let B := Windows.windowFunction (11 / 10) N
  have hAB : A ≤ B := windowFunction_order N
  have hB : 0 < H - B := by dsimp [B]; linarith
  have hA : 0 < H - A := by linarith
  have hA0 : 0 ≤ A := by unfold A Windows.windowFunction; positivity
  have hl : 0 ≤ 1 / (H - A) - 1 := by
    have hden : H - A ≤ 1 := by linarith
    have hrec : 1 ≤ 1 / (H - A) := (le_div_iff₀ hA).mpr (by simpa using hden)
    linarith
  have hlr : 1 / (H - A) - 1 ≤ 1 / (H - B) - 1 := by
    have h := one_div_le_one_div_of_le hB (show H - B ≤ H - A by linarith)
    linarith
  obtain ⟨hf, hc⟩ := ncard_le_real_interval_length (eligibleSources H N)
    (1 / (H - A) - 1) (1 / (H - B) - 1) hl hlr (by
      intro n hn
      have h := (eligibleSources_inverse_interval H N n hH).mp hn
      exact h.2.2)
  have heq : (1 / (H - B) - 1) - (1 / (H - A) - 1) =
      (B - A) / ((H - A) * (H - B)) := by
    field_simp
    ring
  rw [heq] at hc
  have hgap : B - A = (1 / 10 : ℝ) * (N : ℝ) ^ (-(5 / 4 : ℝ)) := windowFunction_gap N
  rw [hgap] at hc
  exact ⟨hf, hc⟩

/-- Reserving an endpoint and taking a floor cannot increase the demand past `W N`. -/
theorem jobDemand_le_width_mul_target (N : ℕ) (W H : ℝ) (hW : 0 ≤ W)
    (hN : N ∈ Windows.admissible H) : (Jobs.jobDemand W H : ℝ) ≤ W * (N : ℝ) := by
  have hH := Jobs.eligible_height_pos hN
  have ha := Jobs.maximumWidth_pos_of_eligible hN
  have hr : 0 ≤ Jobs.endpointReserve H := by unfold Jobs.endpointReserve; positivity
  have hratio : (W - Jobs.endpointReserve H) / Jobs.maximumWidth H ≤ W / Jobs.maximumWidth H :=
    div_le_div_of_nonneg_right (by linarith) ha.le
  have hfloor := Nat.floor_mono hratio
  have hfloor' := Nat.floor_le (div_nonneg hW ha.le)
  have hd : (Jobs.jobDemand W H : ℝ) ≤ W / Jobs.maximumWidth H :=
    (show (Jobs.jobDemand W H : ℝ) ≤ (⌊W / Jobs.maximumWidth H⌋₊ : ℝ) by exact_mod_cast hfloor).trans hfloor'
  have heq : W / Jobs.maximumWidth H = W * (Jobs.windowFirst H : ℝ) := by
    unfold Jobs.maximumWidth
    simp
  rw [heq] at hd
  have hfirst : (Jobs.windowFirst H : ℝ) ≤ N := by exact_mod_cast Nat.sInf_le hN
  exact hd.trans (mul_le_mul_of_nonneg_left hfirst hW)

theorem small_height_fourth_parameter (H : ℝ) (hH : 0 < H)
    (hsmall : H ≤ 1 / (40 : ℝ) ^ 4) : ∃ t : ℝ, 40 ≤ t ∧ H = 1 / t ^ 4 := by
  have hs : (40 : ℝ) ^ 4 ≤ 1 / H := by
    apply (le_div_iff₀ hH).mpr
    have h := (le_div_iff₀ (by norm_num : (0 : ℝ) < 40 ^ 4)).mp hsmall
    nlinarith
  have hinv : 0 ≤ 1 / H := by positivity
  let t := (1 / H) ^ (1 / 4 : ℝ)
  have ht : 40 ≤ t := by
    have h := Real.rpow_le_rpow (show (0 : ℝ) ≤ 40 ^ 4 by norm_num) hs
      (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    simpa only [Windows.fourth_root_fourth_power (show (0 : ℝ) ≤ 40 by norm_num)] using h
  have ht4 : t ^ 4 = 1 / H := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast hinv]
    norm_num
  exact ⟨t, ht, by rw [ht4, one_div_one_div]⟩

/-- The denominator estimate rewritten at an actual eligible target `N`. -/
theorem windowLength_lower_at_target (N : ℕ) (H : ℝ) (hN : N ∈ Windows.admissible H)
    (hsmall : H ≤ 1 / (40 : ℝ) ^ 4) :
    (1 / 10 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) - 4 * (N : ℝ) ^ (1 / 2 : ℝ) ≤
      (Jobs.windowLength H : ℝ) := by
  have hH := Jobs.eligible_height_pos hN
  obtain ⟨t, ht, heq⟩ := small_height_fourth_parameter H hH hsmall
  have ht0 : 0 < t := by linarith
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by have := hN.1; omega)
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.1
  rw [heq] at hN ⊢
  have hc := abs_le.mp (Windows.admissible_card_error t ht)
  obtain ⟨hl, hu⟩ := Windows.admissible_outer_bounds t (by linarith) N hN
  have hns : t ^ 4 ≤ (N : ℝ) := by
    have h := mul_nonneg (show 0 ≤ t - 2 by linarith) (sq_nonneg t)
    nlinarith
  have hquarter : t ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    simpa only [Windows.fourth_root_fourth_power ht0.le] using
      Real.rpow_le_rpow (pow_nonneg ht0.le 4) hns (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  have hhalf : t ^ 2 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_le_rpow (pow_nonneg ht0.le 4) hns (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [← Real.rpow_natCast_mul ht0.le] at h
    norm_num at h
    exact h
  have hpow : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) = N := by
    rw [← Real.rpow_add hn0]
    norm_num
  have hmul := mul_le_mul_of_nonneg_right hquarter (Real.rpow_nonneg hn0.le (3 / 4 : ℝ))
  rw [hpow] at hmul
  have hNup : (N : ℝ) ^ (3 / 4 : ℝ) ≤ t ^ 3 + (11 / 10 : ℝ) * t ^ 2 := by
    apply (mul_le_mul_iff_right₀ ht0).mp
    nlinarith
  have hp1 := Real.one_le_rpow hn1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  unfold Jobs.windowLength
  nlinarith [hc.1]

theorem eventually_windowLength_lower_at_target :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ H : ℝ, N ∈ Windows.admissible H →
      (1 / 10 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) - 4 * (N : ℝ) ^ (1 / 2 : ℝ) ≤
        (Jobs.windowLength H : ℝ) := by
  have hlim := Windows.windowFunction_tendsto_zero (11 / 10)
  have hsmall := hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 40 ^ 4)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hsmall
  refine ⟨N₀, ?_⟩
  intro N hN H he
  exact windowLength_lower_at_target N H he (he.2.2.trans (hN₀ N hN).le)

/-- The sharp leading coefficient in (9.3), uniformly for all heights and widths. -/
theorem eventually_fractionalLoad_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ W : ℝ, 0 ≤ W → ∀ H : ℝ,
      Jobs.fractionalLoad N W H ≤
        (1 + ε) * W * (N : ℝ) ^ (1 / 4 : ℝ) / (1 / 10 : ℝ) := by
  have hlim : Filter.Tendsto (fun N : ℕ => 4 * (1 + ε) * (N : ℝ) ^ (-(1 / 4 : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using Filter.Tendsto.const_mul (4 * (1 + ε))
      ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
        tendsto_natCast_atTop_atTop)
  obtain ⟨N₁, hN₁⟩ := eventually_windowLength_lower_at_target
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (hlim.eventually_lt_const (show (0 : ℝ) < (1 / 10) * ε by positivity))
  refine ⟨max 1 (max N₁ N₂), ?_⟩
  intro N hN W hW H
  have hn1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hnN₁ : N₁ ≤ N := (le_max_left N₁ N₂).trans ((le_max_right _ _).trans hN)
  have hnN₂ : N₂ ≤ N := (le_max_right N₁ N₂).trans ((le_max_right _ _).trans hN)
  unfold Jobs.fractionalLoad
  split_ifs with he
  · have hL := hN₁ N hnN₁ H he
    have hsmall := (hN₂ N hnN₂).le
    have hpow : (N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (3 / 4 : ℝ) =
        (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hn0]
      norm_num
    have herror : 4 * (1 + ε) * (N : ℝ) ^ (1 / 2 : ℝ) ≤
        (1 / 10 : ℝ) * ε * (N : ℝ) ^ (3 / 4 : ℝ) := by
      calc
        _ = (4 * (1 + ε) * (N : ℝ) ^ (-(1 / 4 : ℝ))) *
            (N : ℝ) ^ (3 / 4 : ℝ) := by rw [← hpow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hn0.le _)
    have hscaled := mul_le_mul_of_nonneg_left hL (show 0 ≤ 1 + ε by linarith)
    have hdenom : (1 / 10 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) ≤
        (1 + ε) * (Jobs.windowLength H : ℝ) := by nlinarith
    have hLpos : (0 : ℝ) < Jobs.windowLength H := by
      exact_mod_cast Jobs.windowLength_pos_of_eligible he
    have hd := jobDemand_le_width_mul_target N W H hW he
    have hpower : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) = N := by
      rw [← Real.rpow_add hn0]
      norm_num
    have hcompare : (1 / 10 : ℝ) * (W * (N : ℝ)) ≤
        (1 + ε) * W * (N : ℝ) ^ (1 / 4 : ℝ) * (Jobs.windowLength H : ℝ) := by
      calc
        _ = (1 / 10 : ℝ) * (W * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ))) :=
          congrArg (fun x : ℝ => (1 / 10 : ℝ) * (W * x)) hpower.symm
        _ = (W * (N : ℝ) ^ (1 / 4 : ℝ)) *
            ((1 / 10 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) := by ring
        _ ≤ (W * (N : ℝ) ^ (1 / 4 : ℝ)) * ((1 + ε) * (Jobs.windowLength H : ℝ)) :=
          mul_le_mul_of_nonneg_left hdenom (mul_nonneg hW (Real.rpow_nonneg hn0.le _))
        _ = _ := by ring
    apply (div_le_iff₀ hLpos).mpr
    have heq : ((1 + ε) * W * (N : ℝ) ^ (1 / 4 : ℝ) / (1 / 10 : ℝ)) *
        (Jobs.windowLength H : ℝ) =
        10 * ((1 + ε) * W * (N : ℝ) ^ (1 / 4 : ℝ) * (Jobs.windowLength H : ℝ)) := by ring
    rw [heq]
    nlinarith
  · positivity

private theorem inverse_denominator_bound (s A B : ℝ) (hs : 0 < s)
    (hA : 0 ≤ A) (hAB : A ≤ B) (hsmall : s * B ≤ 1 / 2) :
    1 / ((1 / s - A) * (1 / s - B)) ≤ (1 + 8 * s * B) * s ^ 2 := by
  have hB : 0 ≤ B := hA.trans hAB
  have hBlt : B < 1 / s := (lt_div_iff₀ hs).mpr (by nlinarith)
  have hdenB : 0 < 1 / s - B := by linarith
  have hdenA : 0 < 1 / s - A := by linarith
  have hdelta : 0 ≤ s * B := mul_nonneg hs.le hB
  have hfac := mul_nonneg (show 0 ≤ 1 / 2 - s * B by linarith)
    (show 0 ≤ 11 - 8 * (s * B) by linarith)
  have hq : 0 ≤ 8 * (s * B) ^ 2 - 15 * (s * B) + 6 := by nlinarith
  have hq' := mul_nonneg hdelta hq
  have hpoly : 1 ≤ (1 + 8 * s * B) * (1 - s * B) ^ 2 := by nlinarith
  have hden : (1 / s - B) ^ 2 ≤ (1 / s - A) * (1 / s - B) := by
    have h := mul_le_mul_of_nonneg_right (show 1 / s - B ≤ 1 / s - A by linarith) hdenB.le
    nlinarith
  have heq : s ^ 2 * (1 / s - B) ^ 2 = (1 - s * B) ^ 2 := by
    field_simp
  apply (div_le_iff₀ (mul_pos hdenA hdenB)).mpr
  calc
    1 ≤ (1 + 8 * s * B) * (1 - s * B) ^ 2 := hpoly
    _ = ((1 + 8 * s * B) * s ^ 2) * (1 / s - B) ^ 2 := by rw [← heq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

/-- A uniform, quantitative form of the inverse-position count in equation (9.8). -/
theorem eligibleSources_count_bound (s : ℝ) (N : ℕ) (hs : 1 ≤ s)
    (hsmall : s * Windows.windowFunction (11 / 10) N ≤ 1 / 2) :
    (eligibleSources (1 / s) N).Finite ∧
      ((eligibleSources (1 / s) N).ncard : ℝ) ≤
        ((1 / 10 : ℝ) * (1 + 8 * s * Windows.windowFunction (11 / 10) N)) *
          s ^ 2 * (N : ℝ) ^ (-(5 / 4 : ℝ)) + 1 := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hA : 0 ≤ Windows.windowFunction 1 N := by unfold Windows.windowFunction; positivity
  have hBlt : Windows.windowFunction (11 / 10) N < 1 / s :=
    (lt_div_iff₀ hs0).mpr (by nlinarith)
  obtain ⟨hf, hc⟩ := eligibleSources_count_exact (1 / s) N
    ((div_le_one hs0).mpr hs) hBlt
  have hden := inverse_denominator_bound s (Windows.windowFunction 1 N)
    (Windows.windowFunction (11 / 10) N) hs0 hA (windowFunction_order N) hsmall
  have hmul := mul_le_mul_of_nonneg_left hden
    (show 0 ≤ (1 / 10 : ℝ) * (N : ℝ) ^ (-(5 / 4 : ℝ)) by positivity)
  have hprod : ((1 / 10 : ℝ) * (N : ℝ) ^ (-(5 / 4 : ℝ))) *
      ((1 + 8 * s * Windows.windowFunction (11 / 10) N) * s ^ 2) =
      ((1 / 10 : ℝ) * (1 + 8 * s * Windows.windowFunction (11 / 10) N)) *
        s ^ 2 * (N : ℝ) ^ (-(5 / 4 : ℝ)) := by ring
  rw [hprod] at hmul
  simp only [mul_one_div] at hmul
  exact ⟨hf, by linarith⟩

/-- The exact deterministic source support (9.4). -/
theorem source_support (i N : ℕ) (hi : 1 ≤ i) (g : ℝ)
    (hN : N ∈ Windows.admissible g)
    (hlo : (i : ℝ) ^ (-(5 / 4 : ℝ)) ≤ g)
    (hhi : g ≤ (11 / 10 : ℝ) * (i : ℝ) ^ (-(5 / 4 : ℝ))) :
    (1 / Windows.windowFunction (11 / 10) N) ^ (4 / 5 : ℝ) ≤ (i : ℝ) ∧
      (i : ℝ) ≤ ((11 / 10 : ℝ) / Windows.windowFunction 1 N) ^ (4 / 5 : ℝ) := by
  have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hp : 0 < (i : ℝ) ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos hi0 _
  have hA : 0 < Windows.windowFunction 1 N := by unfold Windows.windowFunction; positivity
  have hB : 0 < Windows.windowFunction (11 / 10) N := by unfold Windows.windowFunction; positivity
  have hcancel : ((i : ℝ) ^ (5 / 4 : ℝ)) ^ (4 / 5 : ℝ) = i := by
    rw [← Real.rpow_mul hi0.le]
    norm_num
  constructor
  · have hb : 1 / (i : ℝ) ^ (5 / 4 : ℝ) ≤ Windows.windowFunction (11 / 10) N := by
      simpa only [Real.rpow_neg hi0.le, one_div] using hlo.trans hN.2.2
    have hm := (div_le_iff₀ hp).mp hb
    have hinv : 1 / Windows.windowFunction (11 / 10) N ≤ (i : ℝ) ^ (5 / 4 : ℝ) :=
      (div_le_iff₀ hB).mpr (by nlinarith)
    have h := Real.rpow_le_rpow (show 0 ≤ 1 / Windows.windowFunction (11 / 10) N by positivity)
      hinv (show (0 : ℝ) ≤ 4 / 5 by norm_num)
    simpa only [hcancel] using h
  · have ha : Windows.windowFunction 1 N ≤ (11 / 10 : ℝ) / (i : ℝ) ^ (5 / 4 : ℝ) := by
      simpa only [Real.rpow_neg hi0.le, div_eq_mul_inv] using hN.2.1.trans hhi
    have hm := (le_div_iff₀ hp).mp ha
    have hinv : (i : ℝ) ^ (5 / 4 : ℝ) ≤ (11 / 10 : ℝ) / Windows.windowFunction 1 N :=
      (le_div_iff₀ hA).mpr (by nlinarith)
    have h := Real.rpow_le_rpow hp.le hinv (show (0 : ℝ) ≤ 4 / 5 by norm_num)
    simpa only [hcancel] using h

theorem windowFunction_one_lower (N : ℕ) (hN : 1 ≤ N) :
    1 / (N : ℝ) ≤ Windows.windowFunction 1 N := by
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hdiff : 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) =
      1 / ((N : ℝ) * ((N : ℝ) + 1)) := by field_simp; ring
  have hden : (N : ℝ) ^ 2 ≤ (N : ℝ) * ((N : ℝ) + 1) := by nlinarith
  have hinv := one_div_le_one_div_of_le (pow_pos hn0 2) hden
  have hpow := Real.rpow_le_rpow_of_exponent_le hn1
    (show (-2 : ℝ) ≤ -(5 / 4 : ℝ) by norm_num)
  have heq : 1 / (N : ℝ) ^ 2 = (N : ℝ) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hn0.le]
    norm_num
  rw [heq] at hinv
  unfold Windows.windowFunction
  nlinarith [hinv.trans hpow]

theorem windowFunction_upper_explicit (N : ℕ) (hN : 1 ≤ N) :
    Windows.windowFunction (11 / 10) N ≤
      (1 + 2 * (N : ℝ) ^ (-(1 / 4 : ℝ))) / (N : ℝ) := by
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hbase := one_div_le_one_div_of_le hn0 (show (N : ℝ) ≤ (N : ℝ) + 1 by linarith)
  have hp : (N : ℝ) ^ (-(5 / 4 : ℝ)) = (N : ℝ) ^ (-(1 / 4 : ℝ)) / N := by
    rw [show -(5 / 4 : ℝ) = -(1 / 4 : ℝ) - 1 by norm_num,
      Real.rpow_sub hn0, Real.rpow_one]
  have hnz : 0 ≤ (N : ℝ) ^ (-(5 / 4 : ℝ)) := Real.rpow_nonneg hn0.le _
  have heq : (1 + 2 * (N : ℝ) ^ (-(1 / 4 : ℝ))) / (N : ℝ) =
      1 / (N : ℝ) + 2 * (N : ℝ) ^ (-(5 / 4 : ℝ)) := by rw [hp]; ring
  rw [heq]
  unfold Windows.windowFunction
  linarith

theorem eventually_windowFunction_upper_two :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Windows.windowFunction (11 / 10) N ≤ 2 / (N : ℝ) := by
  have hlim := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
    tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (hlim.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num))
  refine ⟨max 1 N₁, ?_⟩
  intro N hN
  have hn1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hsmall := hN₁ N ((le_max_right _ _).trans hN)
  change (N : ℝ) ^ (-(1 / 4 : ℝ)) < 1 / 2 at hsmall
  have hupper := windowFunction_upper_explicit N hn1
  have hnum : 1 + 2 * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 2 := by linarith
  exact hupper.trans (div_le_div_of_nonneg_right hnum (Nat.cast_nonneg N))

/-- Keeping only whole bins preserves the sharp leading window coefficient. -/
theorem eventually_retainedWindow_sharp_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ S₀ : ℝ, ∀ s ≥ S₀, ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ s →
      (1 / 10 : ℝ) / (1 + ε) * s ^ (3 / 4 : ℝ) ≤
        (Bins.retainedWindow m (1 / s)).card := by
  have hlim : Filter.Tendsto (fun s : ℝ =>
      6 * s ^ (-(1 / 10 : ℝ)) + 2 * s ^ (-(1 / 4 : ℝ)) + s ^ (-(3 / 4 : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).const_mul 6).add
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 2)).add
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4))
  have hε1 : 0 < 1 + ε := by linarith
  obtain ⟨S₁, hS₁⟩ := Filter.eventually_atTop.mp
    (hlim.eventually_lt_const (show (0 : ℝ) < (1 / 10) * ε / (1 + ε) by positivity))
  refine ⟨max ((40 : ℝ) ^ 4) S₁, ?_⟩
  intro s hs m hm hms
  have hs40 : (40 : ℝ) ^ 4 ≤ s := (le_max_left _ _).trans hs
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs40
  have he := Windows.uniform_window_estimates_reciprocal s hs40
  have hc := (abs_le.mp he.card_error).1
  have hl := Bins.retainedWindow_loss_bound s hs40 m hm hms
  have herr := (hS₁ s ((le_max_right _ _).trans hs)).le
  have hpow1 : s ^ (-(1 / 10 : ℝ)) * s ^ (3 / 4 : ℝ) = s ^ (13 / 20 : ℝ) := by
    rw [← Real.rpow_add hs0]; norm_num
  have hpow2 : s ^ (-(1 / 4 : ℝ)) * s ^ (3 / 4 : ℝ) = s ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hs0]; norm_num
  have hpow3 : s ^ (-(3 / 4 : ℝ)) * s ^ (3 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add hs0]; norm_num
  have herror := mul_le_mul_of_nonneg_right herr (Real.rpow_nonneg hs0.le (3 / 4 : ℝ))
  rw [add_mul, add_mul, mul_assoc, hpow1, mul_assoc, hpow2, hpow3] at herror
  have hid : (1 / 10 : ℝ) - (1 / 10 : ℝ) * ε / (1 + ε) = (1 / 10 : ℝ) / (1 + ε) := by
    field_simp
    ring
  have hh := congrArg (fun x : ℝ => x * s ^ (3 / 4 : ℝ)) hid
  nlinarith

/-- A coarse support band, derived from the exact source profile. -/
theorem eventually_source_support_coarse :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ i : ℕ, 1 ≤ i → ∀ g : ℝ,
      N ∈ Windows.admissible g →
      (i : ℝ) ^ (-(5 / 4 : ℝ)) ≤ g →
      g ≤ (11 / 10 : ℝ) * (i : ℝ) ^ (-(5 / 4 : ℝ)) →
      (1 / 2 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) ≤ i ∧
        (i : ℝ) ≤ 2 * (N : ℝ) ^ (4 / 5 : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := eventually_windowFunction_upper_two
  refine ⟨max 1 N₁, ?_⟩
  intro N hN i hi g hg hlo hhi
  have hn1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hB0 : 0 < Windows.windowFunction (11 / 10) N := by unfold Windows.windowFunction; positivity
  have hBl := hN₁ N ((le_max_right _ _).trans hN)
  obtain ⟨hl, hu⟩ := source_support i N hi g hg hlo hhi
  have hlrec : (N : ℝ) / 2 ≤ 1 / Windows.windowFunction (11 / 10) N := by
    apply (le_div_iff₀ hB0).mpr
    have h := (le_div_iff₀ hn0).mp hBl
    nlinarith
  have hlpow := Real.rpow_le_rpow (show 0 ≤ (N : ℝ) / 2 by positivity) hlrec
    (show (0 : ℝ) ≤ 4 / 5 by norm_num)
  have ht : (2 : ℝ) ^ (4 / 5 : ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (4 / 5 : ℝ) ≤ 1)
  have hlow : (1 / 2 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) ≤ ((N : ℝ) / 2) ^ (4 / 5 : ℝ) := by
    rw [Real.div_rpow hn0.le (by norm_num : (0 : ℝ) ≤ 2)]
    have hd : 0 < (2 : ℝ) ^ (4 / 5 : ℝ) := by positivity
    apply (le_div_iff₀ hd).mpr
    nlinarith [mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hn0.le (4 / 5 : ℝ))]
  have hA := windowFunction_one_lower N hn1
  have hA0 : 0 < Windows.windowFunction 1 N := lt_of_lt_of_le (by positivity) hA
  have hurec : (11 / 10 : ℝ) / Windows.windowFunction 1 N ≤ (11 / 10 : ℝ) * N := by
    apply (div_le_iff₀ hA0).mpr
    have h := (div_le_iff₀ hn0).mp hA
    nlinarith
  have hupow := Real.rpow_le_rpow (show 0 ≤ (11 / 10 : ℝ) / Windows.windowFunction 1 N by positivity)
    hurec (show (0 : ℝ) ≤ 4 / 5 by norm_num)
  have hbpow : (11 / 10 : ℝ) ^ (4 / 5 : ℝ) ≤ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 11 / 10)
      (by norm_num : (4 / 5 : ℝ) ≤ 1)
    norm_num at h
    linarith
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 11 / 10) hn0.le] at hupow
  exact ⟨hlow.trans (hlpow.trans hl), hu.trans (hupow.trans
    (mul_le_mul_of_nonneg_right hbpow (Real.rpow_nonneg hn0.le _)))⟩

/-- An eligible principal output forces its parent's scale into a fixed support band. -/
theorem eventually_parent_scale_coarse :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ s : ℝ, (40 : ℝ) ^ 4 ≤ s → ∀ i : ℕ,
      i ∈ Windows.admissible (1 / s) → i ∈ eligibleSources (1 / s) N →
      (1 / 4 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) ≤ s ∧
        s ≤ 4 * (N : ℝ) ^ (4 / 5 : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := eventually_source_support_coarse
  refine ⟨N₀, ?_⟩
  intro N hN s hs i hi he
  have hprof := (Windows.admissible_iff_profile (1 / s) i).mp hi
  have hsource := hN₀ N hN i hi.1 _ he.2 hprof.2.1 hprof.2.2
  have hparent := Bins.window_indices_comparable s hs i hi
  have hz := Real.rpow_nonneg (Nat.cast_nonneg N) (4 / 5 : ℝ)
  constructor <;> nlinarith

/-- Uniform inverse counting on the entire deterministic parent support band. -/
theorem eventually_eligibleSources_sharp_count (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ s : ℝ, 1 ≤ s →
      (1 / 4 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) ≤ s →
      s ≤ 4 * (N : ℝ) ^ (4 / 5 : ℝ) →
      (eligibleSources (1 / s) N).Finite ∧
      ((eligibleSources (1 / s) N).ncard : ℝ) ≤
        (1 / 10 : ℝ) * (1 + ε) * s ^ 2 * (N : ℝ) ^ (-(5 / 4 : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := eventually_windowFunction_upper_two
  have hlim1 : Filter.Tendsto (fun N : ℕ => 8 * (N : ℝ) ^ (-(1 / 5 : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
      tendsto_natCast_atTop_atTop).const_mul 8)
  have hlim2 : Filter.Tendsto (fun N : ℕ => 16 * (N : ℝ) ^ (-(7 / 20 : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 20)).comp
      tendsto_natCast_atTop_atTop).const_mul 16)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hlim1.eventually_lt_const
    (show (0 : ℝ) < min (1 / 2) (ε / 16) by positivity))
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp (hlim2.eventually_lt_const
    (show (0 : ℝ) < (1 / 10) * ε / 2 by positivity))
  refine ⟨max 1 (max N₁ (max N₂ N₃)), ?_⟩
  intro N hN s hs hsl hsu
  have hn1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hnrest := (le_max_right _ _).trans hN
  have hB := hN₁ N ((le_max_left _ _).trans hnrest)
  have hsmall := (hN₂ N ((le_max_left _ _).trans ((le_max_right _ _).trans hnrest))).le
  have hround := (hN₃ N ((le_max_right _ _).trans ((le_max_right _ _).trans hnrest))).le
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hpow : (N : ℝ) ^ (4 / 5 : ℝ) / N = (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
    have h := Real.rpow_sub hn0 (4 / 5 : ℝ) 1
    norm_num at h
    exact h.symm
  have hdelta : s * Windows.windowFunction (11 / 10) N ≤ 8 * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
    calc
      _ ≤ s * (2 / (N : ℝ)) := mul_le_mul_of_nonneg_left hB hs0.le
      _ ≤ (4 * (N : ℝ) ^ (4 / 5 : ℝ)) * (2 / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hsu (by positivity)
      _ = _ := by rw [← hpow]; ring
  have hhalf : s * Windows.windowFunction (11 / 10) N ≤ 1 / 2 :=
    hdelta.trans (hsmall.trans (min_le_left _ _))
  have herr : 8 * s * Windows.windowFunction (11 / 10) N ≤ ε / 2 := by
    have h := hdelta.trans (hsmall.trans (min_le_right _ _))
    linarith
  obtain ⟨hf, hc⟩ := eligibleSources_count_bound s N hs hhalf
  have hspow : (1 / 16 : ℝ) * (N : ℝ) ^ (8 / 5 : ℝ) ≤ s ^ 2 := by
    have hmul := mul_le_mul hsl hsl (by positivity) hs0.le
    have hp : ((N : ℝ) ^ (4 / 5 : ℝ)) ^ 2 = (N : ℝ) ^ (8 / 5 : ℝ) := by
      rw [← Real.rpow_mul_natCast hn0.le]; norm_num
    nlinarith
  have hp1 : (N : ℝ) ^ (8 / 5 : ℝ) * (N : ℝ) ^ (-(5 / 4 : ℝ)) =
      (N : ℝ) ^ (7 / 20 : ℝ) := by rw [← Real.rpow_add hn0]; norm_num
  have hscale : (1 / 16 : ℝ) * (N : ℝ) ^ (7 / 20 : ℝ) ≤
      s ^ 2 * (N : ℝ) ^ (-(5 / 4 : ℝ)) := by
    have h := mul_le_mul_of_nonneg_right hspow (Real.rpow_nonneg hn0.le (-(5 / 4 : ℝ)))
    simpa only [mul_assoc, hp1] using h
  have hp2 : (N : ℝ) ^ (-(7 / 20 : ℝ)) * (N : ℝ) ^ (7 / 20 : ℝ) = 1 := by
    rw [← Real.rpow_add hn0]; norm_num
  have hround' : 1 ≤ ((1 / 10 : ℝ) * ε / 2) *
      (s ^ 2 * (N : ℝ) ^ (-(5 / 4 : ℝ))) := by
    calc
      1 = (16 * (N : ℝ) ^ (-(7 / 20 : ℝ))) *
          ((1 / 16 : ℝ) * (N : ℝ) ^ (7 / 20 : ℝ)) := by
        calc
          1 = (N : ℝ) ^ (-(7 / 20 : ℝ)) * (N : ℝ) ^ (7 / 20 : ℝ) := hp2.symm
          _ = _ := by ring
      _ ≤ ((1 / 10 : ℝ) * ε / 2) *
          ((1 / 16 : ℝ) * (N : ℝ) ^ (7 / 20 : ℝ)) :=
        mul_le_mul_of_nonneg_right hround (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)
  have hm := mul_le_mul_of_nonneg_right herr
    (show 0 ≤ (1 / 10 : ℝ) * (s ^ 2 * (N : ℝ) ^ (-(5 / 4 : ℝ))) by positivity)
  exact ⟨hf, by nlinarith⟩

end TailPacking.Sources
