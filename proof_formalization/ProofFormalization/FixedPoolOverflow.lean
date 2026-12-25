import ProofFormalization.FixedPoolJoint

namespace TailPacking.FixedPoolPrincipal

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
local instance overflowPermutationMeasurableSpace (size : ℕ) : MeasurableSpace (Equiv.Perm (Fin size)) := ⊤

/-- Every listed bin start is a genuine numbered comparison position. -/
theorem binStart_mem_positions {jobs bins : ℕ} (P : Pool jobs bins) (b : Fin bins) :
    Bins.binStart P.initial (P.binIndex b) ∈ positions P := by
  have hp : 0 < capacity P b := capacity_pos P b
  simpa only [numbering, Function.Embedding.coeFn_mk, Nat.add_zero] using
    numbered_position_mem P ⟨b, ⟨0, hp⟩⟩

theorem supported_binStart_mem_window {jobs bins : ℕ} (P : Pool jobs bins)
    (r : Fin jobs) (b : Fin bins) (hscale : (40 : ℝ) ^ 4 ≤ P.scale r)
    (hb : supported P r b) :
    Bins.binStart P.initial (P.binIndex b) ∈ Windows.admissible (jobHeight P r) := by
  have hw := Windows.uniform_window_estimates_reciprocal (P.scale r) hscale
  exact Bins.complete_bin_start_in_window P.initial P.initial_pos (jobHeight P r)
    hw.nonempty hw.finite (P.binIndex b) hb

/-- Retention loss increases the actual input load by at most 100/99.
This is a pointwise estimate, so no joint distribution is assumed. -/
theorem eventually_density_le_input :
    ∃ S₀ : ℝ, ∀ jobs bins : ℕ, ∀ P : Pool jobs bins,
      (∀ r, S₀ ≤ P.scale r) → (∀ r, (P.initial : ℝ) ≤ P.scale r) → ∀ r b,
      density P r b ≤ (100 / 99 : ℝ) * Jobs.fractionalLoad
        (Bins.binStart P.initial (P.binIndex b)) (P.width r) (jobHeight P r) := by
  obtain ⟨S₁, hratio⟩ := BernsteinBins.eventually_retained_fractional_load
  refine ⟨max ((40 : ℝ) ^ 4) S₁, ?_⟩
  intro jobs bins P hscale hinitial r b
  by_cases hb : supported P r b
  · have hwin := supported_binStart_mem_window P r b
      ((le_max_left ((40 : ℝ) ^ 4) S₁).trans (hscale r)) hb
    change Bins.binStart P.initial (P.binIndex b) ∈ Windows.admissible (1 / P.scale r) at hwin
    have h := hratio (P.scale r) ((le_max_right ((40 : ℝ) ^ 4) S₁).trans (hscale r))
      P.initial P.initial_pos (hinitial r) (demand P r)
    simpa only [density, if_pos hb, retained, jobHeight, Jobs.fractionalLoad, if_pos hwin,
      demand, Jobs.windowLength] using h
  · simp only [density, if_neg hb]
    exact mul_nonneg (by norm_num) (Jobs.fractionalLoad_nonneg _ _ _)

/-- The mean occupancy is derived from the actual pre-existing 0.86 load invariant. -/
theorem eventually_pool_density_bound :
    ∃ S₀ : ℝ, ∀ N jobs bins : ℕ, ∀ P : Pool jobs bins, ∀ C K : ℝ,
      Valid P N S₀ C K → ∀ b, (∑ r, density P r b) ≤ (22 / 25 : ℝ) := by
  obtain ⟨S₀, hdensity⟩ := eventually_density_le_input
  refine ⟨S₀, ?_⟩
  intro N jobs bins P C K hP b
  have h := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) =>
    hdensity jobs bins P hP.scale_large hP.initial_le_scale r b)
  rw [← Finset.mul_sum] at h
  have hinput := hP.input_load _ (binStart_mem_positions P b)
  linarith

theorem actualQuota_cast {jobs bins : ℕ} (P : Pool jobs bins) (r : Fin jobs)
    (b : Fin bins) (u : ℝ) : (actualQuota P r b u : ℝ) =
      Concentration.binQuota (leftEndpoint P r b) (rightEndpoint P r b) u :=
  FixedPoolAverages.roundedQuota_cast (endpoints_ordered P r b) u

theorem actualQuota_zero_off_support {jobs bins : ℕ} (P : Pool jobs bins) (r : Fin jobs)
    (b : Fin bins) (u : ℝ) (hb : ¬ supported P r b) : actualQuota P r b u = 0 := by
  have he := endpoints_equal_off_support P r b (by simpa [support] using hb)
  simp [actualQuota, he, FixedPoolAverages.roundedQuota]

/-- The maximum single-job contribution is obtained from its actual row demand,
width cap and complete-bin geometry, without a bound on the number of jobs. -/
theorem eventually_pool_quota_bound :
    ∃ S₀ : ℝ, ∀ N jobs bins : ℕ, ∀ P : Pool jobs bins, ∀ C K : ℝ,
      0 ≤ C → Valid P N S₀ C K → ∀ r b u,
      (actualQuota P r b u : ℝ) ≤ (160 * C + 1) *
        (Bins.binStart P.initial (P.binIndex b) : ℝ) ^ (1 / 10 : ℝ) := by
  obtain ⟨S₁, hquota⟩ := Bins.eventually_job_quota_bound
  refine ⟨max ((40 : ℝ) ^ 4) S₁, ?_⟩
  intro N jobs bins P C K hC hP r b u
  by_cases hb : supported P r b
  · have hs40 := (le_max_left ((40 : ℝ) ^ 4) S₁).trans (hP.scale_large r)
    have hspos : 0 < P.scale r := lt_of_lt_of_le (by norm_num) hs40
    have hheightpos : 0 < jobHeight P r := by unfold jobHeight; positivity
    have hq := hquota (P.scale r) ((le_max_right ((40 : ℝ) ^ 4) S₁).trans (hP.scale_large r))
      P.initial P.initial_pos (hP.initial_le_scale r) (P.width r)
      (Jobs.endpointReserve (jobHeight P r)) C hC (by unfold Jobs.endpointReserve; positivity)
      (hP.reserve_le_width r) (hP.width_cap r) (P.binIndex b) hb (prefixLength P r b) u
    have hcast := congrArg (fun z : ℤ => (z : ℝ)) (actualQuota_eq P r b u hb)
    simp only [Int.cast_natCast] at hcast
    rw [hcast]
    apply hq.trans
    have hstart := (Bins.window_indices_comparable (P.scale r) hs40 _
      (supported_binStart_mem_window P r b hs40 hb)).1
    have hs0 : 0 ≤ P.scale r := (by norm_num : (0 : ℝ) ≤ 40 ^ 4).trans hs40
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs0 hstart (by norm_num)) (by positivity)
  · rw [actualQuota_zero_off_support P r b u hb, Nat.cast_zero]
    positivity


/-- Lowering only the lower scale threshold preserves all actual validity information. -/
theorem Valid.lower_scale_threshold {jobs bins N : ℕ} {P : Pool jobs bins} {S₀ S₁ C K : ℝ}
    (hP : Valid P N S₁ C K) (hS : S₀ ≤ S₁) : Valid P N S₀ C K :=
  { hP with scale_large := fun r => hS.trans (hP.scale_large r) }

def effectiveDemand {jobs bins : ℕ} (P : Pool jobs bins) (r : Fin jobs) (b : Fin bins) : ℕ :=
  if supported P r b then demand P r else 0

theorem density_eq_effectiveDemand {jobs bins : ℕ} (P : Pool jobs bins) (r : Fin jobs) (b : Fin bins) :
    density P r b = (effectiveDemand P r b : ℝ) / (retained P r).card := by
  by_cases hb : supported P r b <;> simp [density, effectiveDemand, hb]

theorem actualQuota_eq_effective_lengthQuota {jobs bins : ℕ} (P : Pool jobs bins)
    (r : Fin jobs) (b : Fin bins) (u : ℝ) :
    (actualQuota P r b u : ℝ) =
      (Bins.quotaAtLengths (effectiveDemand P r b) (capacity P b) (retained P r).card
        (prefixLength P r b) u : ℝ) := by
  by_cases hb : supported P r b
  · have he := congrArg (fun z : ℤ => (z : ℝ)) (actualQuota_eq P r b u hb)
    simpa only [effectiveDemand, if_pos hb, Int.cast_natCast] using he
  · simp [actualQuota_zero_off_support P r b u hb, effectiveDemand, hb, Bins.quotaAtLengths]

/-- One-bin rate after converting the source scale S to the target scale N. -/
def overflowRate (C : ℝ) : ℝ := (1 / 50 : ℝ) ^ 2 / (8 * (160 * C + 1) * (133 / 150 : ℝ))

theorem overflowRate_pos {C : ℝ} (hC : 0 ≤ C) : 0 < overflowRate C := by
  unfold overflowRate
  positivity

/-- Bernstein for the actual quotas in one actual listed bin, with all mean and
single-job bounds derived from the pool's deterministic geometric validity. -/
theorem eventually_one_bin_overflow :
    ∃ S₀ : ℝ, ∀ N jobs bins : ℕ, ∀ P : Pool jobs bins, ∀ C K : ℝ,
      0 ≤ C → Valid P N S₀ C K → ∀ b : Fin bins,
      16 ≤ Bins.binStart P.initial (P.binIndex b) →
      (Concentration.uniformMarks jobs).real
        {u | (9 / 10 : ℝ) * capacity P b ≤ ∑ r, (actualQuota P r b (u r) : ℝ)} ≤
        Real.exp (-(2 * overflowRate C) *
          (Bins.binStart P.initial (P.binIndex b) : ℝ) ^ (11 / 20 : ℝ)) := by
  obtain ⟨S₁, hmean⟩ := eventually_pool_density_bound
  obtain ⟨S₂, hquota⟩ := eventually_pool_quota_bound
  refine ⟨max S₁ S₂, ?_⟩
  intro N jobs bins P C K hC hP b hb
  have hstartpos : (0 : ℝ) < Bins.binStart P.initial (P.binIndex b) := by exact_mod_cast (show 0 < Bins.binStart P.initial (P.binIndex b) by omega)
  have hqbound := hquota N jobs bins P C K hC (hP.lower_scale_threshold (le_max_right S₁ S₂))
  have hmeanbound := hmean N jobs bins P C K (hP.lower_scale_threshold (le_max_left S₁ S₂)) b
  have hload : (∑ r, (effectiveDemand P r b : ℝ) / (retained P r).card) ≤ (22 / 25 : ℝ) := by
    simpa only [← density_eq_effectiveDemand] using hmeanbound
  have htail := BernsteinBins.uniform_lengthQuotas_scaled_capacity jobs
    (fun r => effectiveDemand P r b) (fun r => (retained P r).card) (fun r => prefixLength P r b)
    (capacity P b) (scale := (Bins.binStart P.initial (P.binIndex b) : ℝ))
    (constant := 160 * C + 1) (rho := 22 / 25) (rhoBin := 9 / 10)
    hstartpos (by positivity) (by norm_num) (by norm_num)
    (BernsteinBins.binLength_lower _ hb)
    (fun r u => by rw [← actualQuota_eq_effective_lengthQuota]; exact hqbound r b u) hload
  simpa only [← actualQuota_eq_effective_lengthQuota,
    show ((9 / 10 : ℝ) - 22 / 25) = 1 / 50 by norm_num,
    show ((22 / 25 : ℝ) + (1 / 50 : ℝ) / 3) = 133 / 150 by norm_num,
    show ((1 / 50 : ℝ) ^ 2 / (4 * (160 * C + 1) * (133 / 150 : ℝ))) =
      2 * overflowRate C by unfold overflowRate; field_simp; ring] using htail


def binOverflow {jobs bins : ℕ} (P : Pool jobs bins) (marks : Fin jobs → ℝ) : Prop :=
  ∃ b, (9 / 10 : ℝ) * capacity P b ≤ ∑ r, (actualQuota P r b (marks r) : ℝ)

/-- The exact source-scale Bernstein rate converts to N^(11/25) uniformly in the pool. -/
theorem eventually_target_bin_overflow (K : ℝ) :
    ∃ N₀ : ℕ, ∃ S₀ : ℝ, ∀ N ≥ N₀, ∀ jobs bins : ℕ, ∀ P : Pool jobs bins,
      ∀ C : ℝ, 0 ≤ C → Valid P N S₀ C K → ∀ b : Fin bins,
      (Concentration.uniformMarks jobs).real
        {u | (9 / 10 : ℝ) * capacity P b ≤ ∑ r, (actualQuota P r b (u r) : ℝ)} ≤
        Real.exp (-overflowRate C * (N : ℝ) ^ (11 / 25 : ℝ)) := by
  obtain ⟨S₀, hbin⟩ := eventually_one_bin_overflow
  obtain ⟨N₁, hcoarse⟩ := eventually_envelope_coarse K
  have hlim : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (4 / 5 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₂, hlarge⟩ := Filter.eventually_atTop.mp (hlim.eventually (Filter.eventually_ge_atTop 32))
  refine ⟨max N₁ N₂, S₀, ?_⟩
  intro N hN jobs bins P C hC hP b
  have hco := hcoarse N ((le_max_left N₁ N₂).trans hN)
  have hstart := (hco.2 _ (hP.narrow_envelope _ (binStart_mem_positions P b))).1
  have hNpow := hlarge N ((le_max_right N₁ N₂).trans hN)
  have hstart16 : 16 ≤ Bins.binStart P.initial (P.binIndex b) := by
    have h : (16 : ℝ) ≤ Bins.binStart P.initial (P.binIndex b) := by linarith
    exact_mod_cast h
  apply (hbin N jobs bins P C K hC hP b hstart16).trans
  apply Real.exp_le_exp.mpr
  have hp := Real.rpow_le_rpow (show 0 ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) by positivity)
    hstart (by norm_num : (0 : ℝ) ≤ 11 / 20)
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg N) _),
    ← Real.rpow_mul (Nat.cast_nonneg N)] at hp
  norm_num at hp
  have hhalf : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (11 / 20 : ℝ) :=
    Real.self_le_rpow_of_le_one (by norm_num) (by norm_num) (by norm_num)
  have hp' := (mul_le_mul_of_nonneg_right hhalf
    (Real.rpow_nonneg (Nat.cast_nonneg N) (11 / 25 : ℝ))).trans hp
  have hmul := mul_le_mul_of_nonneg_left hp' (overflowRate_pos hC).le
  nlinarith

/-- Counting listed bins by their disjoint, nonempty actual position sets. -/
theorem bins_le_positions_card {jobs bins : ℕ} (P : Pool jobs bins) : bins ≤ (positions P).card := by
  rw [← capacity_sum_eq_positions_card P]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun b _ => capacity_pos P b)
  simpa using h

/-- All bin failures have a uniform stretched exponential bound. No independence
between failures of different bins is required. -/
theorem eventually_pool_overflow (C K : ℝ) (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, ∃ S₀ : ℝ, ∀ N ≥ N₀, ∀ jobs bins : ℕ, ∀ P : Pool jobs bins,
      Valid P N S₀ C K →
      (Concentration.uniformMarks jobs).real {u | binOverflow P u} ≤
        Real.exp (-(overflowRate C / 2) * (N : ℝ) ^ (11 / 25 : ℝ)) := by
  obtain ⟨N₁, S₀, hbin⟩ := eventually_target_bin_overflow K
  obtain ⟨N₂, hcoarse⟩ := eventually_envelope_coarse K
  have habsorb := BernsteinBins.eventually_polynomial_absorbed 3 (4 / 5) (11 / 25)
    (overflowRate C) (by norm_num) (overflowRate_pos hC)
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually habsorb)
  refine ⟨max N₁ (max N₂ N₃), S₀, ?_⟩
  intro N hN jobs bins P hP
  letI := Concentration.uniformMarks_probability jobs
  have hn₁ : N₁ ≤ N := by omega
  have hn₂ : N₂ ≤ N := by omega
  have hn₃ : N₃ ≤ N := by omega
  have hco := hcoarse N hn₂
  have hnreal : (1 : ℝ) ≤ N := by exact_mod_cast hco.1
  have hcard := positions_card_bound (Real.one_le_rpow hnreal (by norm_num)) (positions P)
    (fun i hi => (hco.2 i (hP.narrow_envelope i hi)).2)
  have hbcard : (bins : ℝ) ≤ (positions P).card := by exact_mod_cast bins_le_positions_card P
  have hbins : (bins : ℝ) ≤ 3 * (N : ℝ) ^ (4 / 5 : ℝ) := hbcard.trans hcard
  let bad : Fin bins → Set (Fin jobs → ℝ) := fun b =>
    {u | (9 / 10 : ℝ) * capacity P b ≤ ∑ r, (actualQuota P r b (u r) : ℝ)}
  have he : {u | binOverflow P u} = ⋃ b ∈ (Finset.univ : Finset (Fin bins)), bad b := by
    ext u
    simp [binOverflow, bad]
  rw [he]
  calc
    _ ≤ ∑ b, (Concentration.uniformMarks jobs).real (bad b) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ : Fin bins, Real.exp (-overflowRate C * (N : ℝ) ^ (11 / 25 : ℝ)) :=
      Finset.sum_le_sum (fun b _ => hbin N hn₁ jobs bins P C hC hP b)
    _ = (bins : ℝ) * Real.exp (-overflowRate C * (N : ℝ) ^ (11 / 25 : ℝ)) := by simp
    _ ≤ (3 * (N : ℝ) ^ (4 / 5 : ℝ)) * Real.exp (-overflowRate C * (N : ℝ) ^ (11 / 25 : ℝ)) :=
      mul_le_mul_of_nonneg_right hbins (Real.exp_nonneg _)
    _ ≤ _ := hN₃ N hn₃

theorem quotaInvalid_subset_binOverflow {jobs bins : ℕ} (P : Pool jobs bins) :
    {u | ¬ QuotaValid P u} ⊆ {u | binOverflow P u} := by
  intro u hu
  simp only [QuotaValid, not_forall, not_le] at hu
  obtain ⟨b, hb⟩ := hu
  have hr : (capacity P b : ℝ) < ∑ r, (actualQuota P r b (u r) : ℝ) := by exact_mod_cast hb
  have hc : (0 : ℝ) ≤ capacity P b := Nat.cast_nonneg _
  exact ⟨b, by nlinarith⟩


/-- A common positive rate for capacity failures and the three principal-load layers. -/
def fullPoolRate (C : ℝ) : ℝ := min principalRate (overflowRate C / 2)

theorem fullPoolRate_pos {C : ℝ} (hC : 0 ≤ C) : 0 < fullPoolRate C :=
  lt_min principalRate_pos (half_pos (overflowRate_pos hC))

/-- All four actual fixed-pool failure layers, with no conditioning on quota validity.
Every analytic estimate is derived from the stated deterministic geometry and fresh marks. -/
theorem eventually_fixed_pool_failure_tail (C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∃ N₀ : ℕ, ∃ S₀ Z₀ : ℝ, ∀ N ≥ N₀, ∀ jobs bins : ℕ, ∀ P : Pool jobs bins,
      Valid P N S₀ C K → ∀ {Ω : Type} {full : MeasurableSpace Ω},
      ∀ (prob : Measure Ω) [IsProbabilityMeasure prob] (G : GroupFamily P Ω full),
      FreshGroups G prob N Z₀ →
      ((sourceLaw P).prod prob).real
        {x | binOverflow P x.1.1 ∨ (85 / 100 : ℝ) ≤ actualPrincipal G N x} ≤
        4 * Real.exp (-fullPoolRate C * (N : ℝ) ^ (7 / 50 : ℝ)) := by
  obtain ⟨N₁, S₁, hcapacity⟩ := eventually_pool_overflow C K hC
  obtain ⟨N₂, S₂, Z₀, hprincipal⟩ := eventually_valid_fixed_pool_principal_tail K hK
  refine ⟨max 1 (max N₁ N₂), max S₁ S₂, Z₀, ?_⟩
  intro N hN jobs bins P hP Ω full prob hprob G hG
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₁ : N₁ ≤ N := by omega
  have hn₂ : N₂ ≤ N := by omega
  letI := Concentration.uniformMarks_probability jobs
  let E : Set (Source P × Ω) :=
    ({u | binOverflow P u} ×ˢ (univ : Set (∀ b, Equiv.Perm (Fin (capacity P b))))) ×ˢ (univ : Set Ω)
  let F : Set (Source P × Ω) :=
    {x | QuotaValid P x.1.1 ∧ (85 / 100 : ℝ) ≤ actualPrincipal G N x}
  let error := Real.exp (-fullPoolRate C * (N : ℝ) ^ (7 / 50 : ℝ))
  have hcap := hcapacity N hn₁ jobs bins P (hP.lower_scale_threshold (le_max_left S₁ S₂))
  have hE : ((sourceLaw P).prod prob).real E ≤ error := by
    have he : ((sourceLaw P).prod prob).real E =
        (Concentration.uniformMarks jobs).real {u | binOverflow P u} := by
      simp only [E, sourceLaw, measureReal_prod_prod, probReal_univ, mul_one]
    rw [he]
    apply hcap.trans
    apply Real.exp_le_exp.mpr
    have hp := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (7 / 50 : ℝ) ≤ 11 / 25)
    have hm := mul_le_mul (min_le_right principalRate (overflowRate C / 2)) hp
      (Real.rpow_nonneg (Nat.cast_nonneg N) _) ((half_pos (overflowRate_pos hC)).le)
    simpa only [neg_mul] using neg_le_neg hm
  have hpr := hprincipal N hn₂ jobs bins P C (hP.lower_scale_threshold (le_max_right S₁ S₂)) prob G hG
  have hF : ((sourceLaw P).prod prob).real F ≤ 3 * error := by
    apply hpr.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_right (min_le_left principalRate (overflowRate C / 2))
      (Real.rpow_nonneg (Nat.cast_nonneg N) (7 / 50 : ℝ))
    simpa only [neg_mul] using neg_le_neg hm
  have hsub : {x | binOverflow P x.1.1 ∨ (85 / 100 : ℝ) ≤ actualPrincipal G N x} ⊆ E ∪ F := by
    intro x hx
    by_cases hv : QuotaValid P x.1.1
    · rcases hx with ho | hp
      · exact Or.inl ⟨⟨ho, mem_univ _⟩, mem_univ _⟩
      · exact Or.inr ⟨hv, hp⟩
    · exact Or.inl ⟨⟨quotaInvalid_subset_binOverflow P hv, mem_univ _⟩, mem_univ _⟩
  have hm := measureReal_mono (μ := (sourceLaw P).prod prob) hsub
  have hu := measureReal_union_le (μ := (sourceLaw P).prod prob) E F
  change _ ≤ 4 * error
  linarith

end
end TailPacking.FixedPoolPrincipal
