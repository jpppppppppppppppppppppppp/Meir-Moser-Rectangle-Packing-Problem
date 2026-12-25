import ProofFormalization.PoolJobQuotas

/-! Boundary jobs retain their complete global cumulative quotas even when only
some of their bins lie in the narrow comparison region. The older full-window
pool remains a correct special case; no closure under intersecting windows is imposed here. -/
namespace TailPacking.PartialPool

open Set MeasureTheory ProbabilityTheory Scheduling FixedPoolPrincipal
open scoped ENNReal ProbabilityTheory BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000

def globalLength {jobs bins : ℕ} (P : Pool jobs bins) (r : Fin jobs) (b : ℕ) : ℕ :=
  if b ∈ Bins.completeBins P.initial (jobHeight P r) then Bins.binLength (Bins.binStart P.initial b) else 0

def globalPrefix {jobs bins : ℕ} (P : Pool jobs bins) (r : Fin jobs) (b : Fin bins) : ℕ :=
  WholeQuotas.prefixLength (globalLength P r) (P.binIndex b)

def leftEndpoint {jobs bins : ℕ} (P : Pool jobs bins) (r : Fin jobs) (b : Fin bins) : ℝ :=
  (demand P r : ℝ) * globalPrefix P r b / (retained P r).card

def rightEndpoint {jobs bins : ℕ} (P : Pool jobs bins) (r : Fin jobs) (b : Fin bins) : ℝ :=
  (demand P r : ℝ) * (globalPrefix P r b + if supported P r b then capacity P b else 0) /
    (retained P r).card

def actualQuota {jobs bins : ℕ} (P : Pool jobs bins) (r : Fin jobs) (b : Fin bins) (u : ℝ) : ℕ :=
  FixedPoolAverages.roundedQuota (leftEndpoint P r b) (rightEndpoint P r b) u

theorem endpoint_difference {jobs bins : ℕ} (P : Pool jobs bins) (r : Fin jobs) (b : Fin bins) :
    rightEndpoint P r b - leftEndpoint P r b = density P r b * capacity P b := by
  by_cases hb : supported P r b
  · simp [rightEndpoint, leftEndpoint, density, hb]; ring
  · simp [rightEndpoint, leftEndpoint, density, hb]

theorem endpoints_ordered {jobs bins : ℕ} (P : Pool jobs bins) (r : Fin jobs) (b : Fin bins) :
    leftEndpoint P r b ≤ rightEndpoint P r b := by
  have h : 0 ≤ density P r b := by unfold density; split <;> positivity
  have hmul := mul_nonneg h (Nat.cast_nonneg (capacity P b))
  rw [← endpoint_difference P r b] at hmul
  linarith

theorem endpoints_equal_off_support {jobs bins : ℕ} (P : Pool jobs bins)
    (r : Fin jobs) (b : Fin bins) (hb : b ∉ support P r) :
    leftEndpoint P r b = rightEndpoint P r b := by
  have hn : ¬ supported P r b := by simpa [support] using hb
  simp [leftEndpoint, rightEndpoint, hn]

/-- Exact agreement with the actual program's quotas without any full-window coverage hypothesis. -/
theorem actualQuota_eq_jobQuota {jobs bins : ℕ} (P : Pool jobs bins)
    (r : Fin jobs) (b : Fin bins) (u : ℝ) (job : JobRecord)
    (hwidth : job.width = P.width r) (hheight : job.height = jobHeight P r) :
    actualQuota P r b u = ActualJobAllocation.jobQuota P.initial job u (P.binIndex b) := by
  have hlength : ActualJobAllocation.retainedBinLength P.initial job = globalLength P r := by
    funext k
    simp only [ActualJobAllocation.retainedBinLength, globalLength, hheight]
  have hdemand : job.demand = demand P r := by simp only [JobRecord.demand, demand, hwidth, hheight]
  have hlocal : globalLength P r (P.binIndex b) = if supported P r b then capacity P b else 0 := by
    simp only [globalLength, supported, capacity]
  have hcast := ActualJobAllocation.jobQuota_cast_eq_quotaAtLengths P.initial job u (P.binIndex b)
  rw [hlength, hdemand, hheight, hlocal] at hcast
  have hord := Int.floor_mono (add_le_add_right (endpoints_ordered P r b) u)
  have hquota : (actualQuota P r b u : ℤ) = Bins.quotaAtLengths (demand P r)
      (if supported P r b then capacity P b else 0) (retained P r).card (globalPrefix P r b) u := by
    simpa [actualQuota, FixedPoolAverages.roundedQuota, leftEndpoint, rightEndpoint,
      Bins.quotaAtLengths, Nat.cast_add, add_comm] using hord
  exact_mod_cast hquota.trans hcast.symm

theorem actualQuota_eq {jobs bins : ℕ} (P : Pool jobs bins) (r : Fin jobs)
    (b : Fin bins) (u : ℝ) (hb : supported P r b) :
    (actualQuota P r b u : ℤ) = Bins.quotaAtLengths (demand P r) (capacity P b)
      (retained P r).card (globalPrefix P r b) u := by
  have hord := Int.floor_mono (add_le_add_right (endpoints_ordered P r b) u)
  simp [leftEndpoint, rightEndpoint, hb] at hord
  simpa [actualQuota, FixedPoolAverages.roundedQuota, leftEndpoint, rightEndpoint, hb,
    Bins.quotaAtLengths, Nat.cast_add, add_comm] using hord

/-- A particular job's full window can be covered, while other jobs remain partial. -/
def CoversJob {jobs bins : ℕ} (P : Pool jobs bins) (r : Fin jobs) : Prop :=
  ∀ b ∈ Bins.completeBins P.initial (jobHeight P r), ∃ j, P.binIndex j = b

/-- Only jobs capable of a positive output need their entire retained window covered. -/
def CoversPositiveJobs {jobs bins : ℕ} (P : Pool jobs bins) (N : ℕ) : Prop :=
  ∀ r : Fin jobs, (∃ b, supported P r b ∧ ∃ i, 0 < load P N r b i) → CoversJob P r

def supportedPositions {jobs bins : ℕ} (P : Pool jobs bins) (r : Fin jobs) : Finset ℕ :=
  (Finset.univ.filter (fun x : Σ b, Fin (capacity P b) => supported P r x.1)).map (numbering P)

theorem supportedPositions_eq_retained {jobs bins : ℕ} (P : Pool jobs bins)
    (r : Fin jobs) (hcover : CoversJob P r) : supportedPositions P r = retained P r := by
  classical
  rw [retained, ← Bins.completeBins_biUnion_eq_retainedWindow P.initial P.initial_pos]
  ext n
  constructor
  · intro hn
    obtain ⟨⟨b, i⟩, hx, rfl⟩ := Finset.mem_map.mp hn
    have hb := (Finset.mem_filter.mp hx).2
    apply Finset.mem_biUnion.mpr
    refine ⟨P.binIndex b, hb, Finset.mem_Ico.mpr ?_⟩
    have hi := i.isLt
    dsimp [capacity] at hi
    change Bins.binStart P.initial (P.binIndex b) ≤
        Bins.binStart P.initial (P.binIndex b) + i.val ∧
      Bins.binStart P.initial (P.binIndex b) + i.val < _
    rw [Bins.binStart]
    omega
  · intro hn
    obtain ⟨b, hb, hn⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨j, hj⟩ := hcover b hb
    have hn' := Finset.mem_Ico.mp hn
    have hi : n - Bins.binStart P.initial (P.binIndex j) < capacity P j := by
      rw [hj]
      dsimp [capacity]
      rw [hj]
      rw [Bins.binStart] at hn'
      omega
    refine Finset.mem_map.mpr ⟨⟨j, ⟨n - Bins.binStart P.initial (P.binIndex j), hi⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simpa only [supported, hj] using hb
    · change Bins.binStart P.initial (P.binIndex j) +
        (n - Bins.binStart P.initial (P.binIndex j)) = n
      rw [hj]
      omega

theorem density_sum_eq {jobs bins : ℕ} (P : Pool jobs bins)
    (r : Fin jobs) (hcover : CoversJob P r) (f : ℕ → ℝ) :
    (∑ x : Σ b, Fin (capacity P b), density P r x.1 * f (numbering P x)) =
      ((demand P r : ℝ) / (retained P r).card) * ∑ i ∈ retained P r, f i := by
  classical
  nth_rw 2 [← supportedPositions_eq_retained P r hcover]
  rw [supportedPositions, Finset.sum_map, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : supported P r x.1 <;> simp [density, hx]

/-- The sharp per-job mean comparison covers zero-output boundary jobs as stated
in the paper: their nonnegative occupied weight is retained on the right. -/
theorem eventually_output_le_weight (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∃ S₀ : ℝ, ∀ N ≥ N₀, ∀ jobs bins : ℕ, ∀ P : Pool jobs bins,
      CoversPositiveJobs P N → (∀ r, S₀ ≤ P.scale r) →
      (∀ r, (P.initial : ℝ) ≤ P.scale r) → ∀ r : Fin jobs,
      (∑ x : Σ b, Fin (capacity P b), density P r x.1 * load P N r x.1 x.2) ≤
        ∑ x : Σ b, Fin (capacity P b), density P r x.1 * weight P N ε x.1 x.2 := by
  classical
  obtain ⟨N₀, S₁, hmean⟩ := Sources.eventually_inheritedMean_upper ε hε
  obtain ⟨S₂, hlength⟩ := Bins.eventually_retainedWindow_card_lower
  refine ⟨N₀, max ((40 : ℝ) ^ 4) (max S₁ S₂), ?_⟩
  intro N hN jobs bins P hpositive hscale hinitial r
  by_cases houtput : ∃ b, supported P r b ∧ ∃ i, 0 < load P N r b i
  · have hcover := hpositive r houtput
    have hs40 := (le_max_left ((40 : ℝ) ^ 4) (max S₁ S₂)).trans (hscale r)
    have hs₁ := (le_max_left S₁ S₂).trans
      ((le_max_right ((40 : ℝ) ^ 4) (max S₁ S₂)).trans (hscale r))
    have hs₂ := (le_max_right S₁ S₂).trans
      ((le_max_right ((40 : ℝ) ^ 4) (max S₁ S₂)).trans (hscale r))
    have hs0 : 0 < P.scale r := lt_of_lt_of_le (by norm_num) hs40
    have hL : (0 : ℝ) < (retained P r).card := by
      have h := hlength (P.scale r) hs₂ P.initial P.initial_pos (hinitial r)
      exact (mul_pos (by norm_num : (0 : ℝ) < 1 / 40)
        (Real.rpow_pos_of_pos hs0 _)).trans_le h
    simp only [load]
    rw [density_sum_eq P r hcover
      (fun i => Jobs.fractionalLoad N (1 / (i : ℝ)) (jobHeight P r - 1 / ((i : ℝ) + 1)))]
    change Sources.inheritedMean N P.initial (P.width r) (1 / P.scale r) ≤ _
    apply (hmean N hN (P.scale r) hs₁ P.initial P.initial_pos (hinitial r) (P.width r)).trans
    change _ ≤ ∑ x : Σ b, Fin (capacity P b), density P r x.1 * positionWeight N ε (numbering P x)
    rw [density_sum_eq P r hcover]
    have hsum : ((retained P r).card : ℝ) *
        ((1 + ε) * (P.scale r) ^ (1 / 4 : ℝ) / ((1 / 10 : ℝ) * (N : ℝ))) ≤
        ∑ i ∈ retained P r, positionWeight N ε i := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro i hi
      have hiwin := Sources.retainedWindow_subset_admissible (P.scale r) hs40 P.initial hi
      exact positionWeight_lower N i ε (P.scale r) hε.le hs0.le
        (Bins.window_indices_comparable (P.scale r) hs40 i hiwin).1
    have hbound := mul_le_mul_of_nonneg_left hsum
      (div_nonneg (Nat.cast_nonneg (demand P r)) hL.le)
    convert hbound using 1
    dsimp [demand, jobHeight]
    field_simp
  · have hzero : ∀ x : Σ b, Fin (capacity P b), density P r x.1 * load P N r x.1 x.2 = 0 := by
      intro x
      by_cases hs : supported P r x.1
      · have hl : load P N r x.1 x.2 = 0 :=
          le_antisymm (le_of_not_gt (fun hp => houtput ⟨x.1, hs, x.2, hp⟩))
            (Jobs.fractionalLoad_nonneg _ _ _)
        rw [hl, mul_zero]
      · simp [density, hs]
    simp only [hzero, Finset.sum_const_zero]
    apply Finset.sum_nonneg
    intro x _
    apply mul_nonneg
    · unfold density; split <;> positivity
    · exact positionWeight_nonneg N _ ε hε.le

/-- Every supported numbered slot is a member of the actual retained window. -/
theorem supported_position_mem_retained {jobs bins : ℕ} (P : Pool jobs bins)
    (r : Fin jobs) (b : Fin bins) (hb : supported P r b) (i : Fin (capacity P b)) :
    numbering P ⟨b, i⟩ ∈ retained P r := by
  rw [retained, ← Bins.completeBins_biUnion_eq_retainedWindow P.initial P.initial_pos]
  apply Finset.mem_biUnion.mpr
  refine ⟨P.binIndex b, hb, Finset.mem_Ico.mpr ?_⟩
  have hi := i.isLt
  dsimp [capacity] at hi
  change Bins.binStart P.initial (P.binIndex b) ≤ Bins.binStart P.initial (P.binIndex b) + i.val ∧
    Bins.binStart P.initial (P.binIndex b) + i.val < _
  rw [Bins.binStart]
  omega

/-- Full-window coverage of one actual job implies coverage of its complete bins. -/
theorem coversJob_of_window_subset {jobs bins : ℕ} (P : Pool jobs bins)
    (r : Fin jobs) (hne : (Windows.admissible (jobHeight P r)).Nonempty)
    (hf : (Windows.admissible (jobHeight P r)).Finite)
    (hsub : Windows.admissible (jobHeight P r) ⊆ (↑(positions P) : Set ℕ)) : CoversJob P r := by
  intro b hb
  have hstart := Bins.complete_bin_start_in_window P.initial P.initial_pos (jobHeight P r) hne hf b hb
  obtain ⟨⟨c, i⟩, _, heq⟩ := Finset.mem_map.mp (hsub hstart)
  refine ⟨c, ?_⟩
  by_contra hnebin
  have hc : Bins.binStart P.initial b ∈ LabelLedger.indices P.initial (P.binIndex c) := by
    rw [← heq]
    have hi := i.isLt
    dsimp [capacity] at hi
    change Bins.binStart P.initial (P.binIndex c) + i.val ∈ Finset.Ico _ _
    apply Finset.mem_Ico.mpr
    rw [Bins.binStart]
    omega
  have hbself : Bins.binStart P.initial b ∈ LabelLedger.indices P.initial b :=
    Finset.mem_Ico.mpr ⟨le_rfl, Bins.binStart_strictMono P.initial P.initial_pos (Nat.lt_succ_self b)⟩
  exact Finset.disjoint_left.mp (LabelLedger.indices_disjoint P.initial P.initial_pos hnebin) hc hbself

/-- The coverage premise is discharged by a statement about potential output
computed from job heights alone, with no reference to sampled quotas. -/
theorem coversPositiveJobs_of_potential_windows {jobs bins : ℕ} (P : Pool jobs bins) (N : ℕ)
    (hscale : ∀ r, (40 : ℝ) ^ 4 ≤ P.scale r)
    (hcover : ∀ r : Fin jobs, (∃ i ∈ Windows.admissible (jobHeight P r),
      N ∈ Windows.admissible (jobHeight P r - 1 / ((i : ℝ) + 1))) →
        Windows.admissible (jobHeight P r) ⊆ (↑(positions P) : Set ℕ)) : CoversPositiveJobs P N := by
  intro r hpositive
  obtain ⟨b, hb, i, hi⟩ := hpositive
  have hm := Sources.retainedWindow_subset_admissible (P.scale r) (hscale r) P.initial
    (supported_position_mem_retained P r b hb i)
  have hN := Sources.positive_fractionalLoad_eligible N _ _ hi
  have he := Windows.uniform_window_estimates_reciprocal (P.scale r) (hscale r)
  exact coversJob_of_window_subset P r he.nonempty he.finite (hcover r ⟨_, hm, hN⟩)

def averagedLoad {jobs bins : ℕ} (P : Pool jobs bins) (N : ℕ) (u : Fin jobs → ℝ) : ℝ :=
  FixedPoolAverages.algebraicObservable bins (capacity P) (leftEndpoint P) (rightEndpoint P)
    (load P N) (weight P N (1 / 1000)) u

/-- The global-prefix quota observable retains the same sharp mean budget with
partial boundary jobs and with no full-window closure assumption on their union. -/
theorem eventually_mean_le (K : ℝ) (hK : 0 ≤ K) :
    ∃ N₀ : ℕ, ∃ S₀ : ℝ, ∀ N ≥ N₀, ∀ jobs bins : ℕ, ∀ P : Pool jobs bins,
      CoversPositiveJobs P N → (∀ r, S₀ ≤ P.scale r) →
      (∀ r, (P.initial : ℝ) ≤ P.scale r) →
      (∀ i ∈ positions P,
        (N : ℝ) ^ (4 / 5 : ℝ) - K * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) ≤ (i : ℝ) ∧
        (i : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
          K * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ)) →
      (∫ u, averagedLoad P N u ∂Concentration.uniformMarks jobs) ≤ (81 / 100 : ℝ) := by
  obtain ⟨N₁, S₀, houtput⟩ := eventually_output_le_weight (1 / 1000) (by norm_num)
  obtain ⟨N₂, hweight⟩ := eventually_total_weight_le K hK
  refine ⟨max N₁ N₂, S₀, ?_⟩
  intro N hN jobs bins P hcover hscale hinitial henvelope
  letI := Concentration.uniformMarks_probability jobs
  have hmean := FixedPoolAverages.integral_algebraicObservable_le_weights
    (Concentration.uniformMarks jobs) (fun r u => u r)
    (FixedPoolAverages.uniformMarks_coordinateLaw jobs) bins (capacity P)
    (leftEndpoint P) (rightEndpoint P) (density P) (endpoint_difference P)
    (load P N) (weight P N (1 / 1000))
    (houtput N ((le_max_left N₁ N₂).trans hN) jobs bins P hcover hscale hinitial)
  apply hmean.trans
  have hw := hweight N ((le_max_right N₁ N₂).trans hN) (positions P) henvelope
  simpa only [positions, Finset.sum_map, weight] using hw

end
end TailPacking.PartialPool
