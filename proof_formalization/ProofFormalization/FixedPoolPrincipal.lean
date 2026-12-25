import ProofFormalization.SourcePoolBounds
import ProofFormalization.SourceRowMean
import ProofFormalization.SourceMean
import ProofFormalization.WholeAllocation
import ProofFormalization.FixedPoolAverages
import ProofFormalization.MainGroupProcess
import ProofFormalization.BernsteinBins
import ProofFormalization.PoolSampling

/-!
# A fixed geometric source pool

The data below describes actual consecutive floor bins and actual inherited row
jobs. Analytic inequalities are proved from these data and separately listed
geometric validity conditions. They are not fields containing the desired mean.
-/
namespace TailPacking.FixedPoolPrincipal

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Finite source-pool data before its fresh quota and permutation marks. -/
structure Pool (jobCount binCount : ℕ) where
  initial : ℕ
  initial_pos : 1 ≤ initial
  width : Fin jobCount → ℝ
  scale : Fin jobCount → ℝ
  binIndex : Fin binCount ↪o ℕ

def capacity {jobs bins : ℕ} (P : Pool jobs bins) (b : Fin bins) : ℕ :=
  Bins.binLength (Bins.binStart P.initial (P.binIndex b))

def jobHeight {jobs bins : ℕ} (P : Pool jobs bins) (r : Fin jobs) : ℝ := 1 / P.scale r

def demand {jobs bins : ℕ} (P : Pool jobs bins) (r : Fin jobs) : ℕ :=
  Jobs.jobDemand (P.width r) (jobHeight P r)

def retained {jobs bins : ℕ} (P : Pool jobs bins) (r : Fin jobs) : Finset ℕ :=
  Bins.retainedWindow P.initial (jobHeight P r)

def supported {jobs bins : ℕ} (P : Pool jobs bins) (r : Fin jobs) (b : Fin bins) : Prop :=
  P.binIndex b ∈ Bins.completeBins P.initial (jobHeight P r)

def support {jobs bins : ℕ} (P : Pool jobs bins) (r : Fin jobs) : Finset (Fin bins) := by
  classical
  exact Finset.univ.filter (supported P r)

def numbering {jobs bins : ℕ} (P : Pool jobs bins) : (Σ b, Fin (capacity P b)) ↪ ℕ where
  toFun x := Bins.binStart P.initial (P.binIndex x.1) + x.2.1
  inj' := by
    rintro ⟨b₁, j₁⟩ ⟨b₂, j₂⟩ heq
    have hj₁ := j₁.isLt
    have hj₂ := j₂.isLt
    have hstart := Bins.binStart_strictMono P.initial P.initial_pos
    have hb : P.binIndex b₁ = P.binIndex b₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hstep := hstart.monotone (show P.binIndex b₁ + 1 ≤ P.binIndex b₂ by omega)
        rw [Bins.binStart] at hstep
        dsimp [capacity] at hj₁ hj₂
        dsimp at heq
        omega
      · have hstep := hstart.monotone (show P.binIndex b₂ + 1 ≤ P.binIndex b₁ by omega)
        rw [Bins.binStart] at hstep
        dsimp [capacity] at hj₁ hj₂
        dsimp at heq
        omega
    have hbb : b₁ = b₂ := P.binIndex.injective hb
    subst b₂
    have hj : j₁ = j₂ := Fin.ext (by dsimp at heq; omega)
    subst j₂
    rfl

def positions {jobs bins : ℕ} (P : Pool jobs bins) : Finset ℕ := Finset.univ.map (numbering P)

def density {jobs bins : ℕ} (P : Pool jobs bins) (r : Fin jobs) (b : Fin bins) : ℝ := by
  classical
  exact if supported P r b then (demand P r : ℝ) / (retained P r).card else 0

def positionWeight (N : ℕ) (ε : ℝ) (i : ℕ) : ℝ :=
  (1 + ε) * (i : ℝ) ^ (1 / 4 : ℝ) / ((1 / 10 : ℝ) * (N : ℝ))

def load {jobs bins : ℕ} (P : Pool jobs bins) (N : ℕ) (r : Fin jobs)
    (b : Fin bins) (i : Fin (capacity P b)) : ℝ :=
  Jobs.fractionalLoad N (1 / (numbering P ⟨b, i⟩ : ℝ))
    (jobHeight P r - 1 / ((numbering P ⟨b, i⟩ : ℝ) + 1))

def weight {jobs bins : ℕ} (P : Pool jobs bins) (N : ℕ) (ε : ℝ)
    (b : Fin bins) (i : Fin (capacity P b)) : ℝ := positionWeight N ε (numbering P ⟨b, i⟩)

/-- The finite comparison bins cover every complete bin belonging to a pooled job. -/
def CoversWindows {jobs bins : ℕ} (P : Pool jobs bins) : Prop :=
  ∀ r : Fin jobs, ∀ b ∈ Bins.completeBins P.initial (jobHeight P r), ∃ j, P.binIndex j = b

/-- These are deterministic geometric inputs supplied before the fresh source marks.
Every inequality refers to an actual job or actual comparison index. -/
structure Valid {jobs bins : ℕ} (P : Pool jobs bins) (N : ℕ) (scaleThreshold widthConstant envelope : ℝ) : Prop where
  scale_large : ∀ r, scaleThreshold ≤ P.scale r
  initial_le_scale : ∀ r, (P.initial : ℝ) ≤ P.scale r
  width_nonneg : ∀ r, 0 ≤ P.width r
  reserve_le_width : ∀ r, Jobs.endpointReserve (jobHeight P r) ≤ P.width r
  width_cap : ∀ r, P.width r ≤ widthConstant * (jobHeight P r) ^ (4 / 5 : ℝ)
  demand_pos : ∀ r, 1 ≤ demand P r
  complete_covered : CoversWindows P
  full_windows_covered : ∀ r, Windows.admissible (jobHeight P r) ⊆ (↑(positions P) : Set ℕ)
  input_load : ∀ i ∈ positions P,
    (∑ r, Jobs.fractionalLoad i (P.width r) (jobHeight P r)) ≤ (43 / 50 : ℝ)
  narrow_envelope : ∀ i ∈ positions P,
    (N : ℝ) ^ (4 / 5 : ℝ) - envelope * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) ≤ (i : ℝ) ∧
    (i : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
      envelope * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ)

theorem numbered_position_mem {jobs bins : ℕ} (P : Pool jobs bins)
    (x : Σ b, Fin (capacity P b)) : numbering P x ∈ positions P := by
  exact Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩

theorem positionWeight_nonneg (N i : ℕ) (ε : ℝ) (hε : 0 ≤ ε) : 0 ≤ positionWeight N ε i := by
  unfold positionWeight
  positivity

/-- No task-count estimate is assumed in the fixed-pool data. -/
theorem Valid.job_count_bound {jobs bins : ℕ} {P : Pool jobs bins} {N : ℕ}
    {scaleThreshold widthConstant envelope : ℝ} (hP : Valid P N scaleThreshold widthConstant envelope) :
    (jobs : ℝ) ≤ (43 / 50 : ℝ) * (positions P).card := by
  have h := Sources.pool_card_and_demand_bound (Finset.univ : Finset (Fin jobs))
    P.width (jobHeight P) (positions P) (43 / 50)
    (fun r _ => hP.demand_pos r) (fun r _ => hP.full_windows_covered r)
    (fun i hi => hP.input_load i hi)
  simpa only [Finset.card_univ, Fintype.card_fin] using h.1.trans h.2


/-- Exactly the complete-bin positions of a job are its retained window. -/
theorem supported_positions_eq_retained {jobs bins : ℕ} (P : Pool jobs bins)
    (hcover : CoversWindows P) (r : Fin jobs) :
    (Finset.univ.filter (fun x : Σ b, Fin (capacity P b) => supported P r x.1)).map
      (numbering P) = retained P r := by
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
    obtain ⟨j, hj⟩ := hcover r b hb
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

/-- Transporting the actual dependent bin-position sum introduces no multiplicities. -/
theorem density_sum_eq {jobs bins : ℕ} (P : Pool jobs bins)
    (hcover : CoversWindows P) (r : Fin jobs) (f : ℕ → ℝ) :
    (∑ x : Σ b, Fin (capacity P b), density P r x.1 * f (numbering P x)) =
      ((demand P r : ℝ) / (retained P r).card) * ∑ i ∈ retained P r, f i := by
  classical
  nth_rw 2 [← supported_positions_eq_retained P hcover r]
  rw [Finset.sum_map, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : supported P r x.1 <;> simp [density, hx]

/-- The actual output term in the bin mass partition equals the inherited-row mean. -/
theorem density_load_eq_inheritedMean {jobs bins : ℕ} (P : Pool jobs bins)
    (hcover : CoversWindows P) (N : ℕ) (r : Fin jobs) :
    (∑ x : Σ b, Fin (capacity P b), density P r x.1 * load P N r x.1 x.2) =
      Sources.inheritedMean N P.initial (P.width r) (jobHeight P r) := by
  exact density_sum_eq P hcover r
    (fun i => Jobs.fractionalLoad N (1 / (i : ℝ)) (jobHeight P r - 1 / ((i : ℝ) + 1)))

/-- The comparison weight is monotone in its integer source position. -/
theorem positionWeight_lower (N i : ℕ) (ε s : ℝ) (hε : 0 ≤ ε) (hs : 0 ≤ s)
    (hi : s ≤ (i : ℝ)) :
    (1 + ε) * s ^ (1 / 4 : ℝ) / ((1 / 10 : ℝ) * (N : ℝ)) ≤ positionWeight N ε i := by
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs hi (by norm_num)) (by linarith))
    (by positivity)

/-- Analytic output comparison, derived from the actual retained-window mean.
The constants are uniform in the finite pool and its deterministic history. -/
theorem eventually_actual_output_le_weight (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∃ S₀ : ℝ, ∀ N ≥ N₀, ∀ jobs bins : ℕ, ∀ P : Pool jobs bins,
      CoversWindows P → (∀ r, S₀ ≤ P.scale r) →
      (∀ r, (P.initial : ℝ) ≤ P.scale r) → ∀ r : Fin jobs,
      (∑ x : Σ b, Fin (capacity P b), density P r x.1 * load P N r x.1 x.2) ≤
        ∑ x : Σ b, Fin (capacity P b), density P r x.1 * weight P N ε x.1 x.2 := by
  classical
  obtain ⟨N₀, S₁, hmean⟩ := Sources.eventually_inheritedMean_upper ε hε
  obtain ⟨S₂, hlength⟩ := Bins.eventually_retainedWindow_card_lower
  refine ⟨N₀, max ((40 : ℝ) ^ 4) (max S₁ S₂), ?_⟩
  intro N hN jobs bins P hcover hscale hinitial r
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
  rw [density_load_eq_inheritedMean P hcover N r]
  change Sources.inheritedMean N P.initial (P.width r) (1 / P.scale r) ≤ _
  apply (hmean N hN (P.scale r) hs₁ P.initial P.initial_pos (hinitial r) (P.width r)).trans
  change _ ≤ ∑ x : Σ b, Fin (capacity P b), density P r x.1 * positionWeight N ε (numbering P x)
  rw [density_sum_eq P hcover r]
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


/-- Total retained-bin length before the indicated global bin, in the paper's order. -/
def prefixLength {jobs bins : ℕ} (P : Pool jobs bins) (r : Fin jobs) (b : Fin bins) : ℕ :=
  ∑ a ∈ (Finset.univ.filter (fun a : Fin bins => a < b ∧ supported P r a)), capacity P a

def leftEndpoint {jobs bins : ℕ} (P : Pool jobs bins) (r : Fin jobs) (b : Fin bins) : ℝ :=
  (demand P r : ℝ) * prefixLength P r b / (retained P r).card

def rightEndpoint {jobs bins : ℕ} (P : Pool jobs bins) (r : Fin jobs) (b : Fin bins) : ℝ :=
  (demand P r : ℝ) * (prefixLength P r b + if supported P r b then capacity P b else 0) /
    (retained P r).card

def actualQuota {jobs bins : ℕ} (P : Pool jobs bins) (r : Fin jobs) (b : Fin bins) (u : ℝ) : ℕ :=
  FixedPoolAverages.roundedQuota (leftEndpoint P r b) (rightEndpoint P r b) u

theorem endpoint_difference {jobs bins : ℕ} (P : Pool jobs bins) (r : Fin jobs) (b : Fin bins) :
    rightEndpoint P r b - leftEndpoint P r b = density P r b * capacity P b := by
  by_cases hb : supported P r b
  · simp [rightEndpoint, leftEndpoint, density, hb]
    ring
  · simp [rightEndpoint, leftEndpoint, density, hb]

theorem endpoints_ordered {jobs bins : ℕ} (P : Pool jobs bins) (r : Fin jobs) (b : Fin bins) :
    leftEndpoint P r b ≤ rightEndpoint P r b := by
  have h : 0 ≤ density P r b := by unfold density; split <;> positivity
  have := mul_nonneg h (Nat.cast_nonneg (capacity P b))
  rw [← endpoint_difference P r b] at this
  linarith

theorem endpoints_equal_off_support {jobs bins : ℕ} (P : Pool jobs bins)
    (r : Fin jobs) (b : Fin bins) (hb : b ∉ support P r) :
    leftEndpoint P r b = rightEndpoint P r b := by
  have h : ¬ supported P r b := by simpa [support] using hb
  simp [leftEndpoint, rightEndpoint, h]

/-- The natural quotas are exactly the paper's cumulative floor differences. -/
theorem actualQuota_eq {jobs bins : ℕ} (P : Pool jobs bins) (r : Fin jobs)
    (b : Fin bins) (u : ℝ) (hb : supported P r b) :
    (actualQuota P r b u : ℤ) = Bins.quotaAtLengths (demand P r) (capacity P b)
      (retained P r).card (prefixLength P r b) u := by
  have hord := Int.floor_mono (add_le_add_right (endpoints_ordered P r b) u)
  simp [leftEndpoint, rightEndpoint, hb] at hord
  simpa [actualQuota, FixedPoolAverages.roundedQuota, leftEndpoint, rightEndpoint, hb,
    Bins.quotaAtLengths, Nat.cast_add, add_comm] using hord

/-- Fixed positive slack suffices: the exact leading constant remains four fifths. -/
theorem eventually_total_weight_le (K : ℝ) (hK : 0 ≤ K) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ positions : Finset ℕ,
      (∀ i ∈ positions,
        (N : ℝ) ^ (4 / 5 : ℝ) - K * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) ≤ (i : ℝ) ∧
        (i : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
          K * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ)) →
      (∑ i ∈ positions, positionWeight N (1 / 1000) i) ≤ (81 / 100 : ℝ) := by
  obtain ⟨S₀, _, hS₀⟩ := SourceMean.eventually_weight_sum_le K 0 hK (by norm_num)
    (epsilon := 1 / 1000) (by norm_num)
  have hlim : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (4 / 5 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (Filter.eventually_ge_atTop S₀))
  refine ⟨N₀, ?_⟩
  intro N hN positions hpositions
  have hsum := hS₀ ((N : ℝ) ^ (4 / 5 : ℝ)) (hN₀ N hN) positions hpositions
  have hp : ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (5 / 4 : ℝ) = (N : ℝ) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg N)]
    norm_num
  have heq : (∑ i ∈ positions, positionWeight N (1 / 1000) i) =
      (1 + 1 / 1000 : ℝ) * ∑ i ∈ positions, SourceMean.positionWeight 0
        ((N : ℝ) ^ (4 / 5 : ℝ)) i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [positionWeight, SourceMean.positionWeight, hp]
    ring
  rw [heq]
  linarith

/-- Actual cumulative quotas and actual inherited loads satisfy the mean budget.
No output estimate or probability tail is included among the hypotheses. -/
theorem eventually_fixed_pool_mean (K : ℝ) (hK : 0 ≤ K) :
    ∃ N₀ : ℕ, ∃ S₀ : ℝ, ∀ N ≥ N₀, ∀ jobs bins : ℕ, ∀ P : Pool jobs bins,
      CoversWindows P → (∀ r, S₀ ≤ P.scale r) →
      (∀ r, (P.initial : ℝ) ≤ P.scale r) →
      (∀ i ∈ positions P,
        (N : ℝ) ^ (4 / 5 : ℝ) - K * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) ≤ (i : ℝ) ∧
        (i : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
          K * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ)) →
      (∫ u, FixedPoolAverages.algebraicObservable bins (capacity P)
        (leftEndpoint P) (rightEndpoint P) (load P N) (weight P N (1 / 1000)) u
          ∂Concentration.uniformMarks jobs) ≤ (81 / 100 : ℝ) := by
  obtain ⟨N₁, S₀, houtput⟩ := eventually_actual_output_le_weight (1 / 1000) (by norm_num)
  obtain ⟨N₂, hweight⟩ := eventually_total_weight_le K hK
  refine ⟨max N₁ N₂, S₀, ?_⟩
  intro N hN jobs bins P hcover hscale hinitial henvelope
  have h₁ := (le_max_left N₁ N₂).trans hN
  have h₂ := (le_max_right N₁ N₂).trans hN
  letI := Concentration.uniformMarks_probability jobs
  have hmean := FixedPoolAverages.integral_algebraicObservable_le_weights
    (Concentration.uniformMarks jobs) (fun r u => u r)
    (FixedPoolAverages.uniformMarks_coordinateLaw jobs) bins (capacity P)
    (leftEndpoint P) (rightEndpoint P) (density P) (endpoint_difference P)
    (load P N) (weight P N (1 / 1000)) (houtput N h₁ jobs bins P hcover hscale hinitial)
  apply hmean.trans
  have hw := hweight N h₂ (positions P) henvelope
  simpa only [positions, Finset.sum_map, weight] using hw

end
end TailPacking.FixedPoolPrincipal
