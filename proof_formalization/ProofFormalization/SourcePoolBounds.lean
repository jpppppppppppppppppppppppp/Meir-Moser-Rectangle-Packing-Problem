import ProofFormalization.CausalBounds
import ProofFormalization.SourceMean

namespace TailPacking.Sources

open Set
open scoped BigOperators

/-- Positive actual demand forces the actual admissibility window to be nonempty. -/
theorem window_nonempty_of_positive_demand (W H : ℝ) (hk : 1 ≤ Jobs.jobDemand W H) :
    (Windows.admissible H).Nonempty := by
  by_contra hn
  have he : Windows.admissible H = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
  have hz : Jobs.jobDemand W H = 0 := by
    simp [Jobs.jobDemand, Geometry.rowDemand, Jobs.maximumWidth, Jobs.windowFirst, he]
  omega

/-- Summing one actual fractional-load profile over a comparison set containing its full window
recovers its demand exactly. -/
theorem sum_fractionalLoad_eq_demand (W H : ℝ) (positions : Finset ℕ)
    (hk : 1 ≤ Jobs.jobDemand W H)
    (hsub : Windows.admissible H ⊆ (↑positions : Set ℕ)) :
    (∑ N ∈ positions, Jobs.fractionalLoad N W H) = (Jobs.jobDemand W H : ℝ) := by
  classical
  have hf : (Windows.admissible H).Finite := positions.finite_toSet.subset hsub
  have hne := window_nonempty_of_positive_demand W H hk
  have hLpos : (0 : ℝ) < Jobs.windowLength H := by
    obtain ⟨N, hN⟩ := hne
    exact_mod_cast Jobs.windowLength_pos_of_eligible hN
  let window := hf.toFinset
  have hwindowSub : window ⊆ positions := by
    intro N hN
    exact hsub (hf.mem_toFinset.mp hN)
  have hsum : (∑ N ∈ positions, Jobs.fractionalLoad N W H) =
      ∑ N ∈ window, Jobs.fractionalLoad N W H := by
    symm
    apply Finset.sum_subset hwindowSub
    intro N hN hn
    have hne : N ∉ Windows.admissible H := fun he => hn (hf.mem_toFinset.mpr he)
    simp only [Jobs.fractionalLoad, if_neg hne]
  rw [hsum]
  calc
    _ = ∑ _N ∈ window, (Jobs.jobDemand W H : ℝ) / Jobs.windowLength H := by
      apply Finset.sum_congr rfl
      intro N hN
      simp only [Jobs.fractionalLoad, if_pos (hf.mem_toFinset.mp hN)]
    _ = (window.card : ℝ) * ((Jobs.jobDemand W H : ℝ) / Jobs.windowLength H) := by simp
    _ = (Jobs.windowLength H : ℝ) * ((Jobs.jobDemand W H : ℝ) / Jobs.windowLength H) := by
      congr 2
      exact_mod_cast (Set.ncard_eq_toFinset_card (Windows.admissible H) hf).symm
    _ = _ := by field_simp

noncomputable def poolLoad {Job : Type*} (jobs : Finset Job) (width height : Job → ℝ) (N : ℕ) : ℝ :=
  ∑ r ∈ jobs, Jobs.fractionalLoad N (width r) (height r)

/-- The actual finite job-pool mass identity. No birth-density estimate is used. -/
theorem pool_mass_identity {Job : Type*} (jobs : Finset Job) (width height : Job → ℝ)
    (positions : Finset ℕ) (hk : ∀ r ∈ jobs, 1 ≤ Jobs.jobDemand (width r) (height r))
    (hsub : ∀ r ∈ jobs, Windows.admissible (height r) ⊆ (↑positions : Set ℕ)) :
    (∑ N ∈ positions, poolLoad jobs width height N) =
      ∑ r ∈ jobs, (Jobs.jobDemand (width r) (height r) : ℝ) := by
  unfold poolLoad
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun r hr => sum_fractionalLoad_eq_demand
    (width r) (height r) positions (hk r hr) (hsub r hr))

/-- The number of valid jobs is controlled by the input load summed over full windows. -/
theorem pool_card_and_demand_bound {Job : Type*} (jobs : Finset Job) (width height : Job → ℝ)
    (positions : Finset ℕ) (ρ : ℝ) (hk : ∀ r ∈ jobs, 1 ≤ Jobs.jobDemand (width r) (height r))
    (hsub : ∀ r ∈ jobs, Windows.admissible (height r) ⊆ (↑positions : Set ℕ))
    (hload : ∀ N ∈ positions, poolLoad jobs width height N ≤ ρ) :
    (jobs.card : ℝ) ≤ ∑ r ∈ jobs, (Jobs.jobDemand (width r) (height r) : ℝ) ∧
      (∑ r ∈ jobs, (Jobs.jobDemand (width r) (height r) : ℝ)) ≤ ρ * positions.card := by
  constructor
  · calc
      (jobs.card : ℝ) = ∑ _r ∈ jobs, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun r hr => by exact_mod_cast hk r hr)
  · rw [← pool_mass_identity jobs width height positions hk hsub]
    calc
      _ ≤ ∑ _N ∈ positions, ρ := Finset.sum_le_sum hload
      _ = _ := by simp [mul_comm]

/-- The narrow deterministic source envelope keeps the leading interval length exact. -/
theorem source_support_narrow (i N : ℕ) (hi : 1 ≤ i) (g : ℝ)
    (hN : N ∈ Windows.admissible g)
    (hprofile : (i : ℝ) ^ (-(5 / 4 : ℝ)) ≤ g ∧
      g ≤ (11 / 10 : ℝ) * (i : ℝ) ^ (-(5 / 4 : ℝ))) :
    (N : ℝ) ^ (4 / 5 : ℝ) - 2 * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) ≤ (i : ℝ) ∧
      (i : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) := by
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.1
  have hn0 : (0 : ℝ) < N := lt_of_lt_of_le (by norm_num) hn1
  have hB0 : 0 < Windows.windowFunction (11 / 10) N := by unfold Windows.windowFunction; positivity
  have hb := windowFunction_upper_explicit N hN.1
  let x := (N : ℝ) ^ (-(1 / 4 : ℝ))
  let S := (N : ℝ) ^ (4 / 5 : ℝ)
  have hx : 0 ≤ x := Real.rpow_nonneg hn0.le _
  have hS : 0 ≤ S := Real.rpow_nonneg hn0.le _
  have hden : 0 < 1 + 2 * x := by positivity
  have hrec : (N : ℝ) / (1 + 2 * x) ≤ 1 / Windows.windowFunction (11 / 10) N := by
    apply (le_div_iff₀ hB0).mpr
    have hm := (le_div_iff₀ hn0).mp hb
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).mpr
    dsimp [x]
    nlinarith
  have hrpow := Real.rpow_le_rpow (show 0 ≤ (N : ℝ) / (1 + 2 * x) by positivity) hrec
    (show (0 : ℝ) ≤ 4 / 5 by norm_num)
  rw [Real.div_rpow hn0.le hden.le] at hrpow
  have hpden : (1 + 2 * x) ^ (4 / 5 : ℝ) ≤ 1 + 2 * x := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + 2 * x by linarith)
      (show (4 / 5 : ℝ) ≤ 1 by norm_num)
  have hrecpow : S / (1 + 2 * x) ≤ S / (1 + 2 * x) ^ (4 / 5 : ℝ) :=
    div_le_div_of_nonneg_left hS (by positivity) hpden
  have hfirst : S - 2 * S * x ≤ S / (1 + 2 * x) := by
    apply (le_div_iff₀ hden).mpr
    nlinarith [mul_nonneg hS (sq_nonneg x)]
  have hsource := (source_support i N hi g hN hprofile.1 hprofile.2).1
  have hlow : S - 2 * S * x ≤ (i : ℝ) := hfirst.trans (hrecpow.trans (hrpow.trans hsource))
  have hSx : S * x = (N : ℝ) ^ (11 / 20 : ℝ) := by
    dsimp [S, x]
    rw [← Real.rpow_add hn0]; norm_num
  have hSthree : S ^ (3 / 4 : ℝ) = (N : ℝ) ^ (3 / 5 : ℝ) := by
    dsimp [S]
    rw [← Real.rpow_mul hn0.le]; norm_num
  have hpcompare := Real.rpow_le_rpow_of_exponent_le hn1
    (show (11 / 20 : ℝ) ≤ 3 / 5 by norm_num)
  have herror : S * x ≤ S ^ (3 / 4 : ℝ) := by rw [hSx, hSthree]; exact hpcompare
  exact ⟨by dsimp [S] at hlow herror; nlinarith,
    CausalBounds.principal_source_upper hi hN hprofile⟩

/-- The whole original parent window lies in the narrow comparison interval whenever
one of its principal outputs is eligible. -/
theorem full_window_in_source_envelope (N i : ℕ) (H : ℝ)
    (hsmall : H ≤ 1 / (40 : ℝ) ^ 4) (hi : i ∈ Windows.admissible H)
    (hN : N ∈ Windows.admissible (H - 1 / ((i : ℝ) + 1))) :
    ∀ j ∈ Windows.admissible H,
      (N : ℝ) ^ (4 / 5 : ℝ) - 4 * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) ≤ (j : ℝ) ∧
      (j : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
        4 * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) := by
  have hprof := (Windows.admissible_iff_profile H i).mp hi
  obtain ⟨hlo, hup⟩ := source_support_narrow i N hi.1 _ hN hprof.2
  have hB : (11 / 10 : ℝ) ^ (4 / 5 : ℝ) ≤ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 11 / 10)
      (by norm_num : (4 / 5 : ℝ) ≤ 1)
    norm_num at h
    linarith
  have hS : 0 ≤ (N : ℝ) ^ (4 / 5 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hiupper : (i : ℝ) ≤ 2 * (N : ℝ) ^ (4 / 5 : ℝ) :=
    hup.trans (mul_le_mul_of_nonneg_right hB hS)
  have hipow := Real.rpow_le_rpow (Nat.cast_nonneg i) hiupper
    (show (0 : ℝ) ≤ 3 / 4 by norm_num)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hS] at hipow
  have htwo : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (3 / 4 : ℝ) ≤ 1)
  have herror : (i : ℝ) ^ (3 / 4 : ℝ) ≤ 2 * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) :=
    hipow.trans (mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hS _))
  intro j hj
  have hspan := abs_le.mp (CausalBounds.admissible_index_span (Jobs.eligible_height_pos hi) hsmall hi hj)
  have hz : 0 ≤ ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) := Real.rpow_nonneg hS _
  constructor <;> linarith

theorem positive_fractionalLoad_eligible (N : ℕ) (W H : ℝ)
    (hload : 0 < Jobs.fractionalLoad N W H) : N ∈ Windows.admissible H := by
  by_contra hn
  simp only [Jobs.fractionalLoad, if_neg hn] at hload
  linarith

/-- Positive actual output, rather than an assumed source position, supplies the full-window envelope. -/
theorem positive_output_full_window_envelope (N i : ℕ) (H : ℝ)
    (hsmall : H ≤ 1 / (40 : ℝ) ^ 4) (hi : i ∈ Windows.admissible H)
    (hload : 0 < Jobs.fractionalLoad N (1 / (i : ℝ)) (H - 1 / ((i : ℝ) + 1))) :
    ∀ j ∈ Windows.admissible H,
      (N : ℝ) ^ (4 / 5 : ℝ) - 4 * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) ≤ (j : ℝ) ∧
      (j : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
        4 * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) :=
  full_window_in_source_envelope N i H hsmall hi (positive_fractionalLoad_eligible N _ _ hload)

end TailPacking.Sources
