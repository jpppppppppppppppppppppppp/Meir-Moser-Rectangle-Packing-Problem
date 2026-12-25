import ProofFormalization.EndpointProcess
import ProofFormalization.MainRows

/-!
# Main-row marks and their principal-gap loads

A uniform mark in [0,1) is mapped affinely to the paper's clipped interval.
Every member uses the same mark; the finite sums below retain this dependence.
-/
namespace TailPacking.MainGroups

open Set MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

noncomputable def unitLaw : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)

instance unitLaw_isProbabilityMeasure : IsProbabilityMeasure unitLaw :=
  Quotas.unitInterval_probability

def markLength (z : ℝ) : ℝ := (1 / 10 : ℝ) - 2 * MainRows.heightMargin z

def clippedMark (z v : ℝ) : ℝ := 1 + MainRows.heightMargin z + markLength z * v

def sampledHeight (z v : ℝ) : ℝ := MainRows.markedHeight z (clippedMark z v)

def positionLoad (N i : ℕ) (z v : ℝ) : ℝ :=
  Jobs.fractionalLoad N (1 / (i : ℝ)) (sampledHeight z v - 1 / ((i : ℝ) + 1))

theorem clippedMark_mem (z v : ℝ) (hz : 0 ≤ markLength z) (hv : v ∈ Icc (0 : ℝ) 1) :
    clippedMark z v ∈ Icc (1 + MainRows.heightMargin z) (11 / 10 - MainRows.heightMargin z) := by
  have h1 := mul_nonneg hz hv.1
  have h2 := mul_le_mul_of_nonneg_left hv.2 hz
  dsimp [clippedMark, markLength] at *
  constructor <;> linarith

theorem measurable_positionLoad (N i : ℕ) (z : ℝ) : Measurable (positionLoad N i z) := by
  unfold positionLoad sampledHeight MainRows.markedHeight clippedMark
  exact (Jobs.measurable_fractionalLoad N).comp (measurable_const.prodMk (by fun_prop))

/-- Exact affine-support integration for one actual main-row member. -/
theorem position_integral_bound (N i : ℕ) (z ε : ℝ) (hN : 1 ≤ N) (hi : 1 ≤ i)
    (hz : 0 < z) (hmark : 0 < markLength z) (hε : 0 ≤ ε)
    (hload : ∀ h : ℝ, Jobs.fractionalLoad N (1 / (i : ℝ)) h ≤
      (1 + ε) * (1 / (i : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ) / (1 / 10 : ℝ)) :
    Integrable (positionLoad N i z) unitLaw ∧
      (∫ v, positionLoad N i z v ∂unitLaw) ≤
        (1 + ε) * z ^ (5 / 4 : ℝ) / (markLength z * (i : ℝ) * (N : ℝ)) := by
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  let a := markLength z * z ^ (-(5 / 4 : ℝ))
  let b := 1 / (z + 1) + (1 + MainRows.heightMargin z) * z ^ (-(5 / 4 : ℝ)) -
    1 / ((i : ℝ) + 1)
  let C := (1 + ε) * (1 / (i : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ) / (1 / 10 : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have haffine : ∀ v : ℝ, sampledHeight z v - 1 / ((i : ℝ) + 1) = b + a * v := by
    intro v
    dsimp [sampledHeight, MainRows.markedHeight, clippedMark, a, b]
    ring
  have hAB := Sources.windowFunction_order N
  obtain ⟨hiL, hbL⟩ := Endpoints.integral_le_support_interval (positionLoad N i z)
    ((Windows.windowFunction 1 N - b) / a) ((Windows.windowFunction (11 / 10) N - b) / a)
    C (measurable_positionLoad N i z)
    (div_le_div_of_nonneg_right (by linarith) ha.le) hC
    (fun v => Jobs.fractionalLoad_nonneg _ _ _) (fun v => hload _) (by
      intro v hv
      have hni : N ∉ Windows.admissible (sampledHeight z v - 1 / ((i : ℝ) + 1)) := by
        intro he
        rw [haffine] at he
        have hl : (Windows.windowFunction 1 N - b) / a ≤ v :=
          (div_le_iff₀ ha).mpr (by linarith [he.2.1])
        have hu : v ≤ (Windows.windowFunction (11 / 10) N - b) / a :=
          (le_div_iff₀ ha).mpr (by linarith [he.2.2])
        exact hv ⟨hl, hu⟩
      simp only [positionLoad, Jobs.fractionalLoad, if_neg hni]) (Ico (0 : ℝ) 1)
  have hgap : (Windows.windowFunction (11 / 10) N - b) / a -
      (Windows.windowFunction 1 N - b) / a = (1 / 10 : ℝ) * (N : ℝ) ^ (-(5 / 4 : ℝ)) / a := by
    rw [← sub_div]
    congr 1
    have h := Sources.windowFunction_gap N
    linarith
  rw [hgap] at hbL
  have hpN : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(5 / 4 : ℝ)) = 1 / N := by
    rw [← Real.rpow_add hn0]; norm_num [Real.rpow_neg_one]
  have hpz : z ^ (-(5 / 4 : ℝ)) * z ^ (5 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add hz]; norm_num
  refine ⟨hiL.restrict, hbL.trans_eq ?_⟩
  dsimp [C, a]
  calc
    _ = (1 + ε) * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(5 / 4 : ℝ))) /
        (markLength z * (i : ℝ) * z ^ (-(5 / 4 : ℝ))) := by ring
    _ = (1 + ε) * (1 / (N : ℝ)) / (markLength z * (i : ℝ) * z ^ (-(5 / 4 : ℝ))) := by rw [hpN]
    _ = _ := by
      field_simp
      nlinarith

/-- The clipped sampling interval retains its sharp limiting length. -/
theorem eventually_markLength_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ Z₀ : ℝ, ∀ z ≥ Z₀, (1 / 10 : ℝ) / (1 + ε) ≤ markLength z := by
  have hlim : Filter.Tendsto (fun z : ℝ => 2 * MainRows.heightMargin z)
      Filter.atTop (nhds 0) := by
    convert (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).const_mul 20 using 1 <;>
      norm_num [MainRows.heightMargin, ← mul_assoc]
  obtain ⟨Z₀, hZ₀⟩ := Filter.eventually_atTop.mp
    (hlim.eventually_lt_const (show (0 : ℝ) < (1 / 10) * ε / (1 + ε) by positivity))
  refine ⟨Z₀, ?_⟩
  intro z hz
  have h := (hZ₀ z hz).le
  have he0 : 0 < 1 + ε := by positivity
  have hid : (1 / 10 : ℝ) - (1 / 10 : ℝ) * ε / (1 + ε) = (1 / 10 : ℝ) / (1 + ε) := by
    field_simp
    ring
  unfold markLength
  linarith

/-- Equation (9.6) for the actual affine uniform height mark, uniformly in the selected member. -/
theorem eventually_position_mean_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∃ Z₀ : ℝ, ∀ N ≥ N₀, ∀ z ≥ Z₀, ∀ i : ℕ, 1 ≤ i → z ≤ (i : ℝ) →
      Integrable (positionLoad N i z) unitLaw ∧
      (∫ v, positionLoad N i z v ∂unitLaw) ≤
        (1 + ε) * (i : ℝ) ^ (1 / 4 : ℝ) / ((1 / 10 : ℝ) * (N : ℝ)) := by
  let η := min 1 (ε / 3)
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : 3 * η ≤ ε := by have := min_le_right (1 : ℝ) (ε / 3); dsimp [η]; linarith
  have hsquare : (1 + η) ^ 2 ≤ 1 + ε := by nlinarith
  obtain ⟨N₁, hN₁⟩ := Sources.eventually_fractionalLoad_upper η hη
  obtain ⟨Z₁, hZ₁⟩ := eventually_markLength_lower η hη
  refine ⟨max 1 N₁, max 1 Z₁, ?_⟩
  intro N hN z hz i hi hzi
  have hn1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hz0 : 0 < z := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hz)
  have hlen := hZ₁ z ((le_max_right _ _).trans hz)
  have hlen0 : 0 < markLength z := lt_of_lt_of_le (by positivity) hlen
  obtain ⟨hint, hbound⟩ := position_integral_bound N i z η hn1 hi hz0 hlen0 hη.le
    (hN₁ N ((le_max_right _ _).trans hN) (1 / (i : ℝ)) (by positivity))
  have hpow := Real.rpow_le_rpow hz0.le hzi (show (0 : ℝ) ≤ 5 / 4 by norm_num)
  have hip : (i : ℝ) ^ (5 / 4 : ℝ) = (i : ℝ) ^ (1 / 4 : ℝ) * i := by
    have h := Real.rpow_add hi0 (1 / 4 : ℝ) 1
    norm_num at h
    exact h
  have hlen' := (div_le_iff₀ (show 0 < 1 + η by positivity)).mp hlen
  refine ⟨hint, hbound.trans ?_⟩
  calc
    _ ≤ (1 + η) * (i : ℝ) ^ (5 / 4 : ℝ) /
        (markLength z * (i : ℝ) * (N : ℝ)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
    _ = (1 + η) * (i : ℝ) ^ (1 / 4 : ℝ) / (markLength z * (N : ℝ)) := by
      rw [hip]
      field_simp
    _ ≤ (1 + η) ^ 2 * (i : ℝ) ^ (1 / 4 : ℝ) / ((1 / 10 : ℝ) * (N : ℝ)) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hm := mul_le_mul_of_nonneg_left hlen'
        (show 0 ≤ (1 + η) * (i : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) by positivity)
      nlinarith
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsquare (by positivity)) (by positivity)

def groupLoad (N : ℕ) (members : Finset ℕ) (z v : ℝ) : ℝ :=
  ∑ i ∈ members, positionLoad N i z v

/-- Sharing a height mark preserves the sum of marginal mean bounds; independence
between members is neither needed nor assumed. -/
theorem eventually_group_mean_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∃ Z₀ : ℝ, ∀ N ≥ N₀, ∀ z ≥ Z₀, ∀ members : Finset ℕ,
      (∀ i ∈ members, 1 ≤ i ∧ z ≤ (i : ℝ)) →
      Integrable (groupLoad N members z) unitLaw ∧
      (∫ v, groupLoad N members z v ∂unitLaw) ≤
        ∑ i ∈ members, (1 + ε) * (i : ℝ) ^ (1 / 4 : ℝ) / ((1 / 10 : ℝ) * (N : ℝ)) := by
  obtain ⟨N₀, Z₀, h⟩ := eventually_position_mean_upper ε hε
  refine ⟨N₀, Z₀, ?_⟩
  intro N hN z hz members hmembers
  have hint : ∀ i ∈ members, Integrable (positionLoad N i z) unitLaw :=
    fun i hi => (h N hN z hz i (hmembers i hi).1 (hmembers i hi).2).1
  refine ⟨integrable_finset_sum members hint, ?_⟩
  unfold groupLoad
  rw [integral_finset_sum members hint]
  exact Finset.sum_le_sum (fun i hi => (h N hN z hz i (hmembers i hi).1 (hmembers i hi).2).2)

/-- A common height permits the exact inverse-position count to control an entire group. -/
theorem groupLoad_count_bound (N : ℕ) (members : Finset ℕ) (z v C : ℝ)
    (hC : 0 ≤ C) (hmembers : ∀ i ∈ members, 1 ≤ i)
    (hf : (Sources.eligibleSources (sampledHeight z v) N).Finite)
    (hload : ∀ i ∈ members, positionLoad N i z v ≤ C) :
    groupLoad N members z v ≤ ((Sources.eligibleSources (sampledHeight z v) N).ncard : ℝ) * C := by
  classical
  let T := members.filter (fun i => i ∈ Sources.eligibleSources (sampledHeight z v) N)
  have hsum : groupLoad N members z v = ∑ i ∈ T, positionLoad N i z v := by
    unfold groupLoad
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hni
    have hn : N ∉ Windows.admissible (sampledHeight z v - 1 / ((i : ℝ) + 1)) := by
      intro he
      exact hni (Finset.mem_filter.mpr ⟨hi, hmembers i hi, he⟩)
    simp only [positionLoad, Jobs.fractionalLoad, if_neg hn]
  have hsub : (↑T : Set ℕ) ⊆ Sources.eligibleSources (sampledHeight z v) N := by
    intro i hi
    change i ∈ T at hi
    exact (Finset.mem_filter.mp hi).2
  have hc := Set.ncard_le_ncard hsub hf
  rw [Set.ncard_coe_finset] at hc
  rw [hsum]
  calc
    _ ≤ ∑ _i ∈ T, C := Finset.sum_le_sum (fun i hi => hload i (Finset.mem_filter.mp hi).1)
    _ = (T.card : ℝ) * C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hC

/-- Every sufficiently large real reference satisfies the already proved height-scale conditions. -/
theorem eventually_heightScale_real :
    ∃ Z₀ : ℝ, ∀ z ≥ Z₀, MainRows.HeightScale z := by
  have hm : Filter.Tendsto (fun z : ℝ => 2 * MainRows.heightMargin z) Filter.atTop (nhds 0) := by
    convert (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).const_mul 20 using 1 <;>
      norm_num [MainRows.heightMargin, ← mul_assoc]
  have hh : Filter.Tendsto (fun z : ℝ => (11 / 10 : ℝ) * z ^ (-(1 / 4 : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (11 / 10)
  have hp := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)
  apply Filter.eventually_atTop.mp
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
    hm.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 10),
    hh.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
    hp.eventually (Filter.eventually_ge_atTop (4 / 3 : ℝ))] with z hz hm hh hp
  exact ⟨hz, hm, hh.le, hp⟩

/-- On the coarse target band, each actual principal gap has the scale in (9.5). -/
theorem eventually_position_upper :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ i : ℕ,
      (1 / 2 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) ≤ (i : ℝ) →
      ∀ z v : ℝ, 0 ≤ positionLoad N i z v ∧
        positionLoad N i z v ≤ 40 * (N : ℝ) ^ (-(11 / 20 : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := Sources.eventually_fractionalLoad_upper 1 (by norm_num)
  refine ⟨max 1 N₁, ?_⟩
  intro N hN i hi z v
  have hn1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp0 : 0 < (N : ℝ) ^ (4 / 5 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hrec := one_div_le_one_div_of_le (show 0 < (1 / 2 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) by positivity) hi
  have hload := hN₁ N ((le_max_right _ _).trans hN) (1 / (i : ℝ)) (by positivity)
    (sampledHeight z v - 1 / ((i : ℝ) + 1))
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

/-- The reciprocal sampled height remains inside the deterministic parent scale band. -/
theorem sampled_height_scale_band (N : ℕ) (hN : 1 ≤ N) (z v : ℝ)
    (hz : 2 ≤ z) (hscale : MainRows.HeightScale z)
    (hzlow : (1 / 2 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) ≤ z)
    (hzupper : z ≤ 2 * (N : ℝ) ^ (4 / 5 : ℝ)) (hv : v ∈ Icc (0 : ℝ) 1) :
    0 < sampledHeight z v ∧ 1 ≤ 1 / sampledHeight z v ∧
      (1 / 4 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) ≤ 1 / sampledHeight z v ∧
      1 / sampledHeight z v ≤ 4 * (N : ℝ) ^ (4 / 5 : ℝ) := by
  have hz0 : 0 < z := by linarith
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hS1 := Real.one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 4 / 5)
  have hlen0 : 0 < markLength z := by unfold markLength; linarith [hscale.margin]
  have hclip := clippedMark_mem z v hlen0.le hv
  obtain ⟨hH0, hHupper⟩ := MainRows.marked_height_bounds hscale hclip.1 hclip.2
  change 0 < sampledHeight z v at hH0
  change sampledHeight z v ≤ (3 / 2 : ℝ) / z at hHupper
  have hU0 : 0 ≤ clippedMark z v := by
    have hm : 0 ≤ MainRows.heightMargin z := by unfold MainRows.heightMargin; positivity
    linarith [hclip.1]
  have hHbase : 1 / (z + 1) ≤ sampledHeight z v := by
    unfold sampledHeight MainRows.markedHeight
    exact le_add_of_nonneg_right (mul_nonneg hU0 (Real.rpow_nonneg hz0.le _))
  have hHone : sampledHeight z v ≤ 1 := by
    have hh := (le_div_iff₀ hz0).mp hHupper
    nlinarith
  have hHlo : 1 / (4 * (N : ℝ) ^ (4 / 5 : ℝ)) ≤ sampledHeight z v :=
    (one_div_le_one_div_of_le (by positivity : 0 < z + 1) (by linarith)).trans hHbase
  have hHhi : sampledHeight z v ≤ 4 / (N : ℝ) ^ (4 / 5 : ℝ) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hh := (le_div_iff₀ hz0).mp hHupper
    have hmul := mul_le_mul_of_nonneg_left hzlow hH0.le
    nlinarith
  refine ⟨hH0, (le_div_iff₀ hH0).mpr (by simpa using hHone), ?_, ?_⟩
  · apply (le_div_iff₀ hH0).mpr
    have hh := (le_div_iff₀ (by positivity)).mp hHhi
    nlinarith
  · apply (div_le_iff₀ hH0).mpr
    have hh := (div_le_iff₀ (by positivity)).mp hHlo
    nlinarith

/-- A whole group has the `N^(-1/5)` bound from the actual inverse count.
The membership set may be any finite set in the band, including an empty set. -/
theorem eventually_group_upper :
    ∃ N₀ : ℕ, ∃ Z₀ : ℝ, ∀ N ≥ N₀, ∀ z ≥ Z₀,
      (1 / 2 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) ≤ z →
      z ≤ 2 * (N : ℝ) ^ (4 / 5 : ℝ) →
      ∀ members : Finset ℕ,
      (∀ i ∈ members, 1 ≤ i ∧ (1 / 2 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) ≤ (i : ℝ)) →
      ∀ v ∈ Icc (0 : ℝ) 1,
        0 ≤ groupLoad N members z v ∧
          groupLoad N members z v ≤ 128 * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := Sources.eventually_eligibleSources_sharp_count 1 (by norm_num)
  obtain ⟨N₂, hN₂⟩ := eventually_position_upper
  obtain ⟨Z₁, hZ₁⟩ := eventually_heightScale_real
  refine ⟨max 1 (max N₁ N₂), max 2 Z₁, ?_⟩
  intro N hN z hz hzlow hzupper members hmembers v hv
  have hn1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hnrest := (le_max_right _ _).trans hN
  have hscale := hZ₁ z ((le_max_right _ _).trans hz)
  obtain ⟨hH0, hs1, hsl, hsu⟩ := sampled_height_scale_band N hn1 z v
    ((le_max_left _ _).trans hz) hscale hzlow hzupper hv
  obtain ⟨hf, hc⟩ := hN₁ N ((le_max_left _ _).trans hnrest) (1 / sampledHeight z v) hs1 hsl hsu
  rw [one_div_one_div] at hf hc
  have hload := groupLoad_count_bound N members z v
    (40 * (N : ℝ) ^ (-(11 / 20 : ℝ))) (by positivity)
    (fun i hi => (hmembers i hi).1) hf (fun i hi =>
      (hN₂ N ((le_max_right _ _).trans hnrest) i (hmembers i hi).2 z v).2)
  have hs0 : 0 < 1 / sampledHeight z v := by positivity
  have hsquare : (1 / sampledHeight z v) ^ 2 ≤ 16 * (N : ℝ) ^ (8 / 5 : ℝ) := by
    have h := mul_le_mul hsu hsu hs0.le (by positivity)
    have hp : ((N : ℝ) ^ (4 / 5 : ℝ)) ^ 2 = (N : ℝ) ^ (8 / 5 : ℝ) := by
      rw [← Real.rpow_mul_natCast hn0.le]; norm_num
    nlinarith
  have hp1 : (N : ℝ) ^ (8 / 5 : ℝ) * (N : ℝ) ^ (-(5 / 4 : ℝ)) *
      (N : ℝ) ^ (-(11 / 20 : ℝ)) = (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
    rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]; norm_num
  refine ⟨Finset.sum_nonneg (fun i _ => Jobs.fractionalLoad_nonneg _ _ _), hload.trans ?_⟩
  calc
    _ ≤ ((1 / 10 : ℝ) * (1 + 1) * (1 / sampledHeight z v) ^ 2 * (N : ℝ) ^ (-(5 / 4 : ℝ))) *
        (40 * (N : ℝ) ^ (-(11 / 20 : ℝ))) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ ((1 / 10 : ℝ) * (1 + 1) * (16 * (N : ℝ) ^ (8 / 5 : ℝ)) * (N : ℝ) ^ (-(5 / 4 : ℝ))) *
        (40 * (N : ℝ) ^ (-(11 / 20 : ℝ))) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsquare (by norm_num)) (by positivity)) (by positivity)
    _ = 128 * ((N : ℝ) ^ (8 / 5 : ℝ) * (N : ℝ) ^ (-(5 / 4 : ℝ)) *
        (N : ℝ) ^ (-(11 / 20 : ℝ))) := by ring
    _ = _ := by rw [hp1]

end
end TailPacking.MainGroups
