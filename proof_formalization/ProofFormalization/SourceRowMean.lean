import ProofFormalization.SourceBounds

namespace TailPacking.Sources

open Set
open scoped BigOperators

/-- Expected principal load of one inherited row after its exact uniform marginal allocation. -/
noncomputable def inheritedMean (N m : ℕ) (W H : ℝ) : ℝ :=
  ((Jobs.jobDemand W H : ℝ) / (Bins.retainedWindow m H).card) *
    ∑ i ∈ Bins.retainedWindow m H,
      Jobs.fractionalLoad N (1 / (i : ℝ)) (H - 1 / ((i : ℝ) + 1))

theorem retainedWindow_subset_admissible (s : ℝ) (hs : (40 : ℝ) ^ 4 ≤ s) (m : ℕ) :
    (↑(Bins.retainedWindow m (1 / s)) : Set ℕ) ⊆ Windows.admissible (1 / s) := by
  have he := Windows.uniform_window_estimates_reciprocal s hs
  rw [Bins.admissible_eq_Ico (1 / s) he.nonempty he.finite]
  exact Bins.retainedIndices_subset _ _ _

/-- The finite sum uses only genuinely eligible positions; its cardinal bound is an actual count. -/
theorem inheritedMean_sum_bound (N m : ℕ) (s C : ℝ) (hs : (40 : ℝ) ^ 4 ≤ s)
    (hC : 0 ≤ C) (hf : (eligibleSources (1 / s) N).Finite)
    (hload : ∀ i ∈ Bins.retainedWindow m (1 / s),
      Jobs.fractionalLoad N (1 / (i : ℝ)) (1 / s - 1 / ((i : ℝ) + 1)) ≤ C) :
    (∑ i ∈ Bins.retainedWindow m (1 / s),
      Jobs.fractionalLoad N (1 / (i : ℝ)) (1 / s - 1 / ((i : ℝ) + 1))) ≤
        ((eligibleSources (1 / s) N).ncard : ℝ) * C := by
  classical
  let F := (Bins.retainedWindow m (1 / s)).filter (fun i => i ∈ eligibleSources (1 / s) N)
  have hsum : (∑ i ∈ Bins.retainedWindow m (1 / s),
      Jobs.fractionalLoad N (1 / (i : ℝ)) (1 / s - 1 / ((i : ℝ) + 1))) =
      ∑ i ∈ F, Jobs.fractionalLoad N (1 / (i : ℝ)) (1 / s - 1 / ((i : ℝ) + 1)) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hn
    have hi1 := (retainedWindow_subset_admissible s hs m hi).1
    have hni : i ∉ eligibleSources (1 / s) N := by
      intro he
      exact hn (Finset.mem_filter.mpr ⟨hi, he⟩)
    have hne : N ∉ Windows.admissible (1 / s - 1 / ((i : ℝ) + 1)) := by
      intro he
      exact hni ⟨hi1, he⟩
    simp only [Jobs.fractionalLoad, if_neg hne]
  have hsub : (↑F : Set ℕ) ⊆ eligibleSources (1 / s) N := by
    intro i hi
    change i ∈ F at hi
    exact (Finset.mem_filter.mp hi).2
  have hc := Set.ncard_le_ncard hsub hf
  rw [Set.ncard_coe_finset] at hc
  rw [hsum]
  calc
    _ ≤ ∑ _i ∈ F, C := Finset.sum_le_sum (fun i hi => hload i (Finset.mem_filter.mp hi).1)
    _ = (F.card : ℝ) * C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hC

/-- The algebraic assembly of the three sharp estimates in equation (9.10). -/
theorem inheritedMean_bound_from_estimates (N m : ℕ) (W s ε : ℝ)
    (hN : 1 ≤ N) (hs : (40 : ℝ) ^ 4 ≤ s) (hε : 0 ≤ ε)
    (hL : (1 / 10 : ℝ) / (1 + ε) * s ^ (3 / 4 : ℝ) ≤
      (Bins.retainedWindow m (1 / s)).card)
    (hf : (eligibleSources (1 / s) N).Finite)
    (hcount : ((eligibleSources (1 / s) N).ncard : ℝ) ≤
      (1 / 10 : ℝ) * (1 + ε) * s ^ 2 * (N : ℝ) ^ (-(5 / 4 : ℝ)))
    (hload : ∀ i ∈ Bins.retainedWindow m (1 / s),
      Jobs.fractionalLoad N (1 / (i : ℝ)) (1 / s - 1 / ((i : ℝ) + 1)) ≤
        (1 + ε) * (N : ℝ) ^ (1 / 4 : ℝ) / ((1 / 10 : ℝ) * s)) :
    inheritedMean N m W (1 / s) ≤
      (1 + ε) ^ 3 * (Jobs.jobDemand W (1 / s) : ℝ) * s ^ (1 / 4 : ℝ) /
        ((1 / 10 : ℝ) * (N : ℝ)) := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have he0 : 0 < 1 + ε := by linarith
  have hp0 : 0 < s ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hs0 _
  have hL0 : (0 : ℝ) < (Bins.retainedWindow m (1 / s)).card :=
    lt_of_lt_of_le (by positivity) hL
  let C := (1 + ε) * (N : ℝ) ^ (1 / 4 : ℝ) / ((1 / 10 : ℝ) * s)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsum := inheritedMean_sum_bound N m s C hs hC hf hload
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_right hcount hC)
  have hratio : (Jobs.jobDemand W (1 / s) : ℝ) / (Bins.retainedWindow m (1 / s)).card ≤
      (Jobs.jobDemand W (1 / s) : ℝ) / ((1 / 10 : ℝ) / (1 + ε) * s ^ (3 / 4 : ℝ)) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hL
  have hpN : (N : ℝ) ^ (-(5 / 4 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ) = 1 / N := by
    rw [← Real.rpow_add hn0]
    norm_num [Real.rpow_neg_one]
  have hpS : s ^ 2 / (s ^ (3 / 4 : ℝ) * s) = s ^ (1 / 4 : ℝ) := by
    have hp : s ^ (3 / 4 : ℝ) * s * s ^ (1 / 4 : ℝ) = s ^ 2 := by
      calc
        _ = (s ^ (3 / 4 : ℝ) * s ^ (1 / 4 : ℝ)) * s := by ring
        _ = s ^ 2 := by rw [← Real.rpow_add hs0]; norm_num; ring
    apply (div_eq_iff (by positivity)).mpr
    nlinarith
  unfold inheritedMean
  calc
    _ ≤ ((Jobs.jobDemand W (1 / s) : ℝ) / (Bins.retainedWindow m (1 / s)).card) *
        (((1 / 10 : ℝ) * (1 + ε) * s ^ 2 * (N : ℝ) ^ (-(5 / 4 : ℝ))) * C) :=
      mul_le_mul_of_nonneg_left hsum' (by positivity)
    _ ≤ ((Jobs.jobDemand W (1 / s) : ℝ) / ((1 / 10 : ℝ) / (1 + ε) * s ^ (3 / 4 : ℝ))) *
        (((1 / 10 : ℝ) * (1 + ε) * s ^ 2 * (N : ℝ) ^ (-(5 / 4 : ℝ))) * C) :=
      mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = (1 + ε) ^ 3 * (Jobs.jobDemand W (1 / s) : ℝ) *
        (s ^ 2 / (s ^ (3 / 4 : ℝ) * s)) *
        ((N : ℝ) ^ (-(5 / 4 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ)) / (1 / 10 : ℝ) := by
      dsimp [C]
      field_simp
    _ = _ := by rw [hpN, hpS]; ring

/-- A faithful uniform version of (9.10), for the actual row demand and retained bins. -/
theorem eventually_inheritedMean_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∃ S₀ : ℝ, ∀ N ≥ N₀, ∀ s ≥ S₀, ∀ m : ℕ,
      1 ≤ m → (m : ℝ) ≤ s → ∀ W : ℝ,
      inheritedMean N m W (1 / s) ≤
        (1 + ε) * (Jobs.jobDemand W (1 / s) : ℝ) * s ^ (1 / 4 : ℝ) /
          ((1 / 10 : ℝ) * (N : ℝ)) := by
  classical
  let η := min 1 (ε / 7)
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : 7 * η ≤ ε := by have := min_le_right (1 : ℝ) (ε / 7); dsimp [η]; linarith
  have hcubic : (1 + η) ^ 3 ≤ 1 + ε := by
    have hsq : η ^ 2 ≤ η := by nlinarith
    have hcube : η ^ 3 ≤ η := by nlinarith [mul_le_mul_of_nonneg_left hsq hη.le]
    nlinarith
  obtain ⟨N₁, hN₁⟩ := eventually_fractionalLoad_upper η hη
  obtain ⟨N₂, hN₂⟩ := eventually_eligibleSources_sharp_count η hη
  obtain ⟨N₃, hN₃⟩ := eventually_parent_scale_coarse
  obtain ⟨S₁, hS₁⟩ := eventually_retainedWindow_sharp_lower η hη
  refine ⟨max 1 (max N₁ (max N₂ N₃)), max ((40 : ℝ) ^ 4) S₁, ?_⟩
  intro N hN s hs m hm hms W
  have hn1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hnrest := (le_max_right _ _).trans hN
  have hnN₁ := (le_max_left _ _).trans hnrest
  have hnN₂ := (le_max_left _ _).trans ((le_max_right _ _).trans hnrest)
  have hnN₃ := (le_max_right _ _).trans ((le_max_right _ _).trans hnrest)
  have hs40 : (40 : ℝ) ^ 4 ≤ s := (le_max_left _ _).trans hs
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs40
  have hL := hS₁ s ((le_max_right _ _).trans hs) m hm hms
  by_cases hex : ∃ i ∈ Bins.retainedWindow m (1 / s), i ∈ eligibleSources (1 / s) N
  · obtain ⟨i, hi, hie⟩ := hex
    have hband := hN₃ N hnN₃ s hs40 i (retainedWindow_subset_admissible s hs40 m hi) hie
    obtain ⟨hf, hcount⟩ := hN₂ N hnN₂ s (by linarith) hband.1 hband.2
    have hload : ∀ i ∈ Bins.retainedWindow m (1 / s),
        Jobs.fractionalLoad N (1 / (i : ℝ)) (1 / s - 1 / ((i : ℝ) + 1)) ≤
          (1 + η) * (N : ℝ) ^ (1 / 4 : ℝ) / ((1 / 10 : ℝ) * s) := by
      intro j hj
      have hwin := retainedWindow_subset_admissible s hs40 m hj
      have hjs := (Bins.window_indices_comparable s hs40 j hwin).1
      have hrec := one_div_le_one_div_of_le hs0 hjs
      have hu := hN₁ N hnN₁ (1 / (j : ℝ)) (by positivity) (1 / s - 1 / ((j : ℝ) + 1))
      calc
        _ ≤ (1 + η) * (1 / (j : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ) / (1 / 10 : ℝ) := hu
        _ ≤ (1 + η) * (1 / s) * (N : ℝ) ^ (1 / 4 : ℝ) / (1 / 10 : ℝ) := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrec (by positivity)) (by positivity)) (by norm_num)
        _ = _ := by ring
    have hb := inheritedMean_bound_from_estimates N m W s η hn1 hs40 hη.le hL hf hcount hload
    exact hb.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcubic (Nat.cast_nonneg _)) (by positivity)) (by positivity))
  · have hzero : inheritedMean N m W (1 / s) = 0 := by
      unfold inheritedMean
      have hsum : (∑ i ∈ Bins.retainedWindow m (1 / s),
          Jobs.fractionalLoad N (1 / (i : ℝ)) (1 / s - 1 / ((i : ℝ) + 1))) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hi1 := (retainedWindow_subset_admissible s hs40 m hi).1
        have hni : N ∉ Windows.admissible (1 / s - 1 / ((i : ℝ) + 1)) := by
          intro he
          exact hex ⟨i, hi, hi1, he⟩
        simp only [Jobs.fractionalLoad, if_neg hni]
      rw [hsum, mul_zero]
    rw [hzero]
    positivity

end TailPacking.Sources
