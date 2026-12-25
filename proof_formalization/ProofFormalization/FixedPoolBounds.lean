import ProofFormalization.FixedPoolPrincipal

namespace TailPacking.FixedPoolPrincipal

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

/-- The narrow source interval eventually lies inside the coarse comparison interval. -/
theorem eventually_envelope_coarse (K : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 1 ≤ N ∧ ∀ i : ℕ,
      ((N : ℝ) ^ (4 / 5 : ℝ) - K * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) ≤ (i : ℝ) ∧
      (i : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
        K * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ)) →
      (1 / 2 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) ≤ (i : ℝ) ∧
        (i : ℝ) ≤ 2 * (N : ℝ) ^ (4 / 5 : ℝ) := by
  have hlim : Filter.Tendsto (fun N : ℕ => K * (N : ℝ) ^ (-(1 / 5 : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
      tendsto_natCast_atTop_atTop).const_mul K
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨max 1 N₀, ?_⟩
  intro N hN
  have hn1 := (le_max_left 1 N₀).trans hN
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsmall := hN₀ N ((le_max_right 1 N₀).trans hN)
  have hpower : ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) =
      (N : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
    rw [← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    norm_num
  have hB : (11 / 10 : ℝ) ^ (4 / 5 : ℝ) ≤ (11 / 10 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 11 / 10)
      (by norm_num : (4 / 5 : ℝ) ≤ 1)
  have hS0 := Real.rpow_pos_of_pos hn0 (4 / 5 : ℝ)
  have herr := mul_le_mul_of_nonneg_left hsmall.le hS0.le
  rw [← mul_assoc, mul_comm ((N : ℝ) ^ (4 / 5 : ℝ)) K, mul_assoc, ← hpower] at herr
  have hBmul := mul_le_mul_of_nonneg_right hB hS0.le
  refine ⟨hn1, ?_⟩
  intro i hi
  constructor <;> linarith [hi.1, hi.2]

/-- A genuine finite set of source positions has linearly bounded cardinality. -/
theorem positions_card_bound {S : ℝ} (hS : 1 ≤ S) (indices : Finset ℕ)
    (hupper : ∀ i ∈ indices, (i : ℝ) ≤ 2 * S) :
    (indices.card : ℝ) ≤ 3 * S := by
  have hsub : indices ⊆ Finset.range (⌊2 * S⌋₊ + 1) := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_add_one_iff.mpr
      ((Nat.le_floor_iff (by positivity)).mpr (hupper i hi)))
  have hcard := Finset.card_le_card hsub
  simp only [Finset.card_range] at hcard
  have hcardreal : (indices.card : ℝ) ≤ (⌊2 * S⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
  have hfloor := Nat.floor_le (show 0 ≤ 2 * S by linarith)
  linarith

/-- The support set counts actual complete bins exactly, rather than all comparison bins. -/
theorem support_card_eq {jobs bins : ℕ} (P : Pool jobs bins) (hcover : CoversWindows P)
    (r : Fin jobs) : (support P r).card = (Bins.completeBins P.initial (jobHeight P r)).card := by
  classical
  have heq : (support P r).map P.binIndex.toEmbedding = Bins.completeBins P.initial (jobHeight P r) := by
    ext b
    constructor
    · intro hb
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
      exact (Finset.mem_filter.mp hj).2
    · intro hb
      obtain ⟨j, hj⟩ := hcover r b hb
      exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa only [supported, hj] using hb⟩, hj⟩
  simpa using congrArg Finset.card heq

theorem retained_subset_positions {jobs bins : ℕ} (P : Pool jobs bins)
    (hcover : CoversWindows P) (r : Fin jobs) : retained P r ⊆ positions P := by
  rw [← supported_positions_eq_retained P hcover r]
  exact Finset.map_subset_map.mpr (Finset.filter_subset _ _)

/-- Per-job support counts are derived from actual complete bins and the source interval. -/
theorem eventually_support_card_bound :
    ∃ S₀ : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ jobs bins : ℕ, ∀ P : Pool jobs bins,
      CoversWindows P → (∀ r, S₀ ≤ P.scale r) →
      (∀ r, (P.initial : ℝ) ≤ P.scale r) →
      (∀ i ∈ positions P, (i : ℝ) ≤ 2 * (N : ℝ) ^ (4 / 5 : ℝ)) →
      ∀ r : Fin jobs, ((support P r).card : ℝ) ≤ 2 * (N : ℝ) ^ (2 / 25 : ℝ) := by
  obtain ⟨S₁, hS₁⟩ := Bins.eventually_retainedWindow_card_lower
  refine ⟨max ((100 : ℝ) ^ 4) S₁, ?_⟩
  intro N hN jobs bins P hcover hscale hinitial hupper r
  have hs100 := (le_max_left ((100 : ℝ) ^ 4) S₁).trans (hscale r)
  have hs40 : (40 : ℝ) ^ 4 ≤ P.scale r := (by norm_num : (40 : ℝ) ^ 4 ≤ 100 ^ 4).trans hs100
  have hs0 : 0 < P.scale r := lt_of_lt_of_le (by norm_num) hs40
  have hlen := hS₁ (P.scale r) ((le_max_right ((100 : ℝ) ^ 4) S₁).trans (hscale r))
    P.initial P.initial_pos (hinitial r)
  have hLreal : (0 : ℝ) < (retained P r).card :=
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 40) (Real.rpow_pos_of_pos hs0 _)).trans_le hlen
  have hL : 0 < (retained P r).card := by exact_mod_cast hLreal
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hL
  have hiwin := Sources.retainedWindow_subset_admissible (P.scale r) hs40 P.initial hi
  have hscaleup := (Bins.window_indices_comparable (P.scale r) hs40 i hiwin).1.trans
    (hupper i (retained_subset_positions P hcover r hi))
  have hcount := Bins.completeBins_card_bound (P.scale r) hs100 P.initial P.initial_pos
  rw [support_card_eq P hcover]
  apply hcount.trans
  have hp := Real.rpow_le_rpow hs0.le hscaleup (by norm_num : (0 : ℝ) ≤ 1 / 10)
  have htwo : (2 : ℝ) ^ (1 / 10 : ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 / 10 : ℝ) ≤ 1)
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg N) _),
    ← Real.rpow_mul (Nat.cast_nonneg N)] at hp
  norm_num at hp
  exact hp.trans (mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg (Nat.cast_nonneg N) _))

/-- Uniform actual task count, derived from occupancy and distinct source positions. -/
theorem eventually_pool_job_count (K : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ jobs bins : ℕ, ∀ P : Pool jobs bins,
      ∀ scaleThreshold widthConstant : ℝ, Valid P N scaleThreshold widthConstant K →
      (jobs : ℝ) ≤ 3 * (N : ℝ) ^ (4 / 5 : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := eventually_envelope_coarse K
  refine ⟨N₀, ?_⟩
  intro N hN jobs bins P threshold C hP
  have hN' := hN₀ N hN
  have hnreal : (1 : ℝ) ≤ N := by exact_mod_cast hN'.1
  have hS1 := Real.one_le_rpow hnreal (by norm_num : (0 : ℝ) ≤ 4 / 5)
  have hcard := positions_card_bound hS1 (positions P)
    (fun i hi => (hN'.2 i (hP.narrow_envelope i hi)).2)
  have hjob := hP.job_count_bound
  have hnonneg : (0 : ℝ) ≤ (positions P).card := Nat.cast_nonneg _
  linarith


/-- Reciprocal tile width yields the actual pointwise principal-load bound. -/
theorem eventually_actual_load_bound :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ i : ℕ,
      (1 / 2 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) ≤ (i : ℝ) → ∀ H : ℝ,
      Jobs.fractionalLoad N (1 / (i : ℝ)) H ∈
        Icc (0 : ℝ) (40 * (N : ℝ) ^ (-(11 / 20 : ℝ))) := by
  obtain ⟨N₁, hN₁⟩ := Sources.eventually_fractionalLoad_upper 1 (by norm_num)
  refine ⟨max 1 N₁, ?_⟩
  intro N hN i hi H
  have hn1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hrec := one_div_le_one_div_of_le
    (show 0 < (1 / 2 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) by positivity) hi
  have hload := hN₁ N ((le_max_right _ _).trans hN) (1 / (i : ℝ)) (by positivity) H
  have hp : (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ) ^ (4 / 5 : ℝ) =
      (N : ℝ) ^ (-(11 / 20 : ℝ)) := by
    rw [← Real.rpow_sub hn0]; norm_num
  refine ⟨Jobs.fractionalLoad_nonneg _ _ _, hload.trans ?_⟩
  calc
    _ ≤ (1 + (1 : ℝ)) * (1 / ((1 / 2 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ))) *
        (N : ℝ) ^ (1 / 4 : ℝ) / (1 / 10 : ℝ) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrec (by norm_num)) (by positivity)) (by norm_num)
    _ = 40 * ((N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ) ^ (4 / 5 : ℝ)) := by ring
    _ = _ := by rw [hp]

/-- The constant-slack weights are smaller than the common load bound. -/
theorem actual_weight_bound (N i : ℕ) (hN : 1 ≤ N)
    (hi : (i : ℝ) ≤ 2 * (N : ℝ) ^ (4 / 5 : ℝ)) :
    positionWeight N (1 / 1000) i ∈ Icc (0 : ℝ) (40 * (N : ℝ) ^ (-(11 / 20 : ℝ))) := by
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hn1
  have hipow := Real.rpow_le_rpow (Nat.cast_nonneg i) hi (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn0.le _), ← Real.rpow_mul hn0.le] at hipow
  norm_num at hipow
  have htwo : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hiup := hipow.trans (mul_le_mul_of_nonneg_right htwo (by positivity))
  have hpower : (N : ℝ) ^ (1 / 5 : ℝ) / (N : ℝ) = (N : ℝ) ^ (-(4 / 5 : ℝ)) := by
    have h := (Real.rpow_sub hn0 (1 / 5 : ℝ) 1).symm
    norm_num at h
    exact h
  have hpowle := Real.rpow_le_rpow_of_exponent_le hn1
    (by norm_num : (-(4 / 5 : ℝ)) ≤ -(11 / 20 : ℝ))
  refine ⟨positionWeight_nonneg N i _ (by norm_num), ?_⟩
  calc
    positionWeight N (1 / 1000) i ≤
        (1 + 1 / 1000 : ℝ) * (2 * (N : ℝ) ^ (1 / 5 : ℝ)) /
          ((1 / 10 : ℝ) * (N : ℝ)) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hiup (by norm_num)) (by positivity)
    _ = (1001 / 50 : ℝ) * ((N : ℝ) ^ (1 / 5 : ℝ) / (N : ℝ)) := by ring
    _ ≤ (1001 / 50 : ℝ) * (N : ℝ) ^ (-(11 / 20 : ℝ)) := by
      rw [hpower]
      exact mul_le_mul_of_nonneg_left hpowle (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem positionAverage_mem_Icc {n : ℕ} (f : Fin n → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i, f i ∈ Icc (0 : ℝ) B) :
    FixedPoolAverages.positionAverage f ∈ Icc (0 : ℝ) B := by
  by_cases hn : n = 0
  · subst n
    simp [FixedPoolAverages.positionAverage, hB]
  have hnreal : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  constructor
  · exact div_nonneg (Finset.sum_nonneg (fun i _ => (hf i).1)) hnreal.le
  · apply (div_le_iff₀ hnreal).mpr
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hf i).2)
    simpa [mul_comm] using h

/-- Both source types are evaluated on actual comparison positions. -/
theorem eventually_pool_coefficient_bound (K : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ jobs bins : ℕ, ∀ P : Pool jobs bins,
      (∀ i ∈ positions P,
        (N : ℝ) ^ (4 / 5 : ℝ) - K * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) ≤ (i : ℝ) ∧
        (i : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
          K * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ)) →
      (∀ r b i, load P N r b i ∈ Icc (0 : ℝ) (40 * (N : ℝ) ^ (-(11 / 20 : ℝ)))) ∧
      (∀ b i, weight P N (1 / 1000) b i ∈ Icc (0 : ℝ) (40 * (N : ℝ) ^ (-(11 / 20 : ℝ)))) ∧
      ∀ r b, |FixedPoolAverages.positionAverage (load P N r b) -
        FixedPoolAverages.positionAverage (weight P N (1 / 1000) b)| ≤
          40 * (N : ℝ) ^ (-(11 / 20 : ℝ)) := by
  obtain ⟨N₁, hcoarse⟩ := eventually_envelope_coarse K
  obtain ⟨N₂, hload⟩ := eventually_actual_load_bound
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN jobs bins P henvelope
  have hNcoarse := hcoarse N ((le_max_left N₁ N₂).trans hN)
  have hloadall : ∀ r b i, load P N r b i ∈ Icc (0 : ℝ) (40 * (N : ℝ) ^ (-(11 / 20 : ℝ))) := by
    intro r b i
    exact hload N ((le_max_right N₁ N₂).trans hN) (numbering P ⟨b, i⟩)
      (hNcoarse.2 _ (henvelope _ (numbered_position_mem P _))).1 _
  have hweightall : ∀ b i, weight P N (1 / 1000) b i ∈
      Icc (0 : ℝ) (40 * (N : ℝ) ^ (-(11 / 20 : ℝ))) := by
    intro b i
    exact actual_weight_bound N _ hNcoarse.1
      (hNcoarse.2 _ (henvelope _ (numbered_position_mem P _))).2
  refine ⟨hloadall, hweightall, ?_⟩
  intro r b
  have hl := positionAverage_mem_Icc (load P N r b) (by positivity) (hloadall r b)
  have hw := positionAverage_mem_Icc (weight P N (1 / 1000) b) (by positivity) (hweightall b)
  exact abs_le.mpr ⟨by linarith [hl.1, hw.2], by linarith [hl.2, hw.1]⟩

end
end TailPacking.FixedPoolPrincipal
