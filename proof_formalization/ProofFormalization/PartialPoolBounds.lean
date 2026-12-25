import ProofFormalization.PartialPool

namespace TailPacking.PartialPool

open Set MeasureTheory ProbabilityTheory FixedPoolPrincipal
open scoped ENNReal ProbabilityTheory BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000

/-- A broad past-measurable comparison set controls the number of source jobs.
Only the actual working-bin positions enter the narrow sharp mean envelope. -/
structure Valid {jobs bins : ℕ} (P : Pool jobs bins) (N : ℕ)
    (scaleThreshold widthConstant envelope : ℝ) (comparison : Finset ℕ) : Prop where
  scale_large : ∀ r, scaleThreshold ≤ P.scale r
  initial_le_scale : ∀ r, (P.initial : ℝ) ≤ P.scale r
  width_nonneg : ∀ r, 0 ≤ P.width r
  reserve_le_width : ∀ r, Jobs.endpointReserve (jobHeight P r) ≤ P.width r
  width_cap : ∀ r, P.width r ≤ widthConstant * (jobHeight P r) ^ (4 / 5 : ℝ)
  demand_pos : ∀ r, 1 ≤ demand P r
  positive_covered : CoversPositiveJobs P N
  full_windows_comparison : ∀ r, Windows.admissible (jobHeight P r) ⊆ (↑comparison : Set ℕ)
  positions_comparison : positions P ⊆ comparison
  comparison_upper : ∀ i ∈ comparison, (i : ℝ) ≤ 2 * (N : ℝ) ^ (4 / 5 : ℝ)
  input_load : ∀ i ∈ comparison,
    (∑ r, Jobs.fractionalLoad i (P.width r) (jobHeight P r)) ≤ (43 / 50 : ℝ)
  narrow_envelope : ∀ i ∈ positions P,
    (N : ℝ) ^ (4 / 5 : ℝ) - envelope * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) ≤ (i : ℝ) ∧
    (i : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
      envelope * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ)

/-- Boundary jobs are counted using their whole windows in the broad comparison
set; no false full-window containment in the narrow working bins is required. -/
theorem Valid.job_count_bound {jobs bins : ℕ} {P : Pool jobs bins} {N : ℕ}
    {scaleThreshold widthConstant envelope : ℝ} {comparison : Finset ℕ}
    (hP : Valid P N scaleThreshold widthConstant envelope comparison) (hN : 1 ≤ N) :
    (jobs : ℝ) ≤ 3 * (N : ℝ) ^ (4 / 5 : ℝ) := by
  have hm := Sources.pool_card_and_demand_bound (Finset.univ : Finset (Fin jobs))
    P.width (jobHeight P) comparison (43 / 50)
    (fun r _ => hP.demand_pos r) (fun r _ => hP.full_windows_comparison r)
    (fun i hi => hP.input_load i hi)
  have hjob : (jobs : ℝ) ≤ (43 / 50 : ℝ) * comparison.card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using hm.1.trans hm.2
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hc := positions_card_bound (Real.one_le_rpow hn (by norm_num)) comparison hP.comparison_upper
  have hcn : (0 : ℝ) ≤ comparison.card := Nat.cast_nonneg _
  linarith

theorem support_card_le {jobs bins : ℕ} (P : Pool jobs bins) (r : Fin jobs) :
    (support P r).card ≤ (Bins.completeBins P.initial (jobHeight P r)).card := by
  have hsub : (support P r).map P.binIndex.toEmbedding ⊆ Bins.completeBins P.initial (jobHeight P r) := by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hb
    exact (Finset.mem_filter.mp hc).2
  simpa using Finset.card_le_card hsub

/-- A partial job touches no more bins than its actual complete window. For a
nonempty support, one real working-bin member supplies the needed scale bound. -/
theorem support_card_bound {jobs bins : ℕ} (P : Pool jobs bins) (N : ℕ)
    (hscale : ∀ r, (100 : ℝ) ^ 4 ≤ P.scale r)
    (hupper : ∀ i ∈ positions P, (i : ℝ) ≤ 2 * (N : ℝ) ^ (4 / 5 : ℝ)) :
    ∀ r : Fin jobs, ((support P r).card : ℝ) ≤ 2 * (N : ℝ) ^ (2 / 25 : ℝ) := by
  intro r
  by_cases hne : (support P r).Nonempty
  · obtain ⟨b, hb⟩ := hne
    have hs40 : (40 : ℝ) ^ 4 ≤ P.scale r := (by norm_num : (40 : ℝ) ^ 4 ≤ 100 ^ 4).trans (hscale r)
    have hs0 : 0 < P.scale r := lt_of_lt_of_le (by norm_num) hs40
    let i : Fin (capacity P b) := ⟨0, capacity_pos P b⟩
    have hi := supported_position_mem_retained P r b ((Finset.mem_filter.mp hb).2) i
    have hiwin := Sources.retainedWindow_subset_admissible (P.scale r) hs40 P.initial hi
    have hscaleup := (Bins.window_indices_comparable (P.scale r) hs40 _ hiwin).1.trans
      (hupper _ (numbered_position_mem P ⟨b, i⟩))
    have hcount := Bins.completeBins_card_bound (P.scale r) (hscale r) P.initial P.initial_pos
    have hsupport : ((support P r).card : ℝ) ≤ (Bins.completeBins P.initial (jobHeight P r)).card := by
      exact_mod_cast support_card_le P r
    apply (hsupport.trans hcount).trans
    have hp := Real.rpow_le_rpow hs0.le hscaleup (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have htwo : (2 : ℝ) ^ (1 / 10 : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (1 / 10 : ℝ) ≤ 1)
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg N) _),
      ← Real.rpow_mul (Nat.cast_nonneg N)] at hp
    norm_num at hp
    exact hp.trans (mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg (Nat.cast_nonneg N) _))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

/-- The first concentration layer for actual global-prefix quotas, including all
zero-output boundary jobs that still compete for permutation positions. -/
theorem eventually_quota_tail (K : ℝ) (hK : 0 ≤ K) :
    ∃ N₀ : ℕ, ∃ S₀ : ℝ, ∀ N ≥ N₀, ∀ jobs bins : ℕ, ∀ P : Pool jobs bins,
      ∀ widthConstant : ℝ, ∀ comparison : Finset ℕ,
      Valid P N S₀ widthConstant K comparison → ∀ u : ℝ, 0 < u →
      (Concentration.uniformMarks jobs).real {marks | (81 / 100 : ℝ) + u ≤ averagedLoad P N marks} ≤
        Real.exp (-(u ^ 2 / 38400) * (N : ℝ) ^ (7 / 50 : ℝ)) := by
  obtain ⟨N₁, S₁, hmean⟩ := eventually_mean_le K hK
  obtain ⟨N₂, hcoeff⟩ := eventually_pool_coefficient_bound K
  obtain ⟨N₃, hcoarse⟩ := eventually_envelope_coarse K
  refine ⟨max 1 (max N₁ (max N₂ N₃)), max S₁ ((100 : ℝ) ^ 4), ?_⟩
  intro N hN jobs bins P C comparison hP u hu
  have hn1 : 1 ≤ N := by omega
  have hnreal : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn₁ : N₁ ≤ N := by omega
  have hn₂ : N₂ ≤ N := by omega
  have hn₃ : N₃ ≤ N := by omega
  letI := Concentration.uniformMarks_probability jobs
  letI := Quotas.unitInterval_probability
  have hindep : iIndepFun (fun (r : Fin jobs) (v : Fin jobs → ℝ) => v r)
      (Concentration.uniformMarks jobs) := by
    exact iIndepFun_pi (μ := fun _ : Fin jobs => volume.restrict (Ico (0 : ℝ) 1))
      (X := fun (_ : Fin jobs) (x : ℝ) => x) (fun _ => measurable_id.aemeasurable)
  have hjob := hP.job_count_bound hn1
  have hgeom := hcoarse N hn₃
  have hbins := support_card_bound P N
    (fun r => (le_max_right S₁ ((100 : ℝ) ^ 4)).trans (hP.scale_large r))
    (fun i hi => (hgeom.2 i (hP.narrow_envelope i hi)).2)
  have hc := (hcoeff N hn₂ jobs bins P hP.narrow_envelope).2.2
  let coeff : Fin jobs → Fin bins → ℝ := fun r b =>
    FixedPoolAverages.positionAverage (load P N r b) -
      FixedPoolAverages.positionAverage (weight P N (1 / 1000) b)
  have htail := QuotaObservable.sparse_quota_observable_stretched_exponential
    (Concentration.uniformMarks jobs) Finset.univ bins (leftEndpoint P) (rightEndpoint P)
    coeff (support P) (fun r _ b hb => endpoints_equal_off_support P r b hb)
    (fun r v => v r) hindep (FixedPoolAverages.uniformMarks_coordinateLaw jobs)
    (N := (N : ℝ)) (Kjob := 3) (Kbin := 2) (Kheight := 40) (u := u)
    hnreal (by norm_num) (by norm_num) (by norm_num) hu
    (by simpa using hjob) (fun r _ => hbins r) (fun r _ b _ => hc r b)
  have hEY := hmean N hn₁ jobs bins P hP.positive_covered
    (fun r => (le_max_left S₁ ((100 : ℝ) ^ 4)).trans (hP.scale_large r))
    hP.initial_le_scale hP.narrow_envelope
  have hexact := FixedPoolAverages.integral_algebraicObservable
    (Concentration.uniformMarks jobs) (fun r v => v r)
    (FixedPoolAverages.uniformMarks_coordinateLaw jobs) bins (capacity P)
    (leftEndpoint P) (rightEndpoint P) (load P N) (weight P N (1 / 1000))
  rw [show (∫ u, averagedLoad P N u ∂Concentration.uniformMarks jobs) = _ from hexact] at hEY
  apply (measureReal_mono (μ := Concentration.uniformMarks jobs) ?_ (measure_ne_top _ _)).trans
    (by simpa only [show (2 * (3 : ℝ) * 2 ^ 2 * 40 ^ 2) = 38400 by norm_num] using htail)
  intro marks hmarks
  change (∑ r, ∑ b, coeff r b * (rightEndpoint P r b - leftEndpoint P r b)) + u ≤
    ∑ r, QuotaObservable.jobObservable bins (leftEndpoint P r) (rightEndpoint P r) (coeff r) (marks r)
  change (81 / 100 : ℝ) + u ≤ _ at hmarks
  dsimp [averagedLoad, FixedPoolAverages.algebraicObservable] at hmarks
  dsimp [coeff]
  linarith

end
end TailPacking.PartialPool
