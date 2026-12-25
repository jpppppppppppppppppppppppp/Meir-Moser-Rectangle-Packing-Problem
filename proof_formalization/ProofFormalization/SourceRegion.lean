import ProofFormalization.ActualSourcePoolData
import ProofFormalization.RuntimeSourceRows

/-! A single finite enlargement of the sharp source interval. Working bins are
selected once by intersection; the construction is not iterated over job windows. -/
namespace TailPacking.ActualSourcePool

open Set PackingState Scheduling FixedPoolPrincipal
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000

def regionPositions (m : ℕ) (bins : Finset ℕ) : Finset ℕ :=
  bins.biUnion (LabelLedger.indices m)

def workingBins (m : ℕ) (S : ℝ) : Finset ℕ :=
  (Finset.range (⌊(11 / 10 : ℝ) ^ (4 / 5 : ℝ) * S + 4 * S ^ (3 / 4 : ℝ)⌋₊ + 1)).filter
    (fun b => (Bins.binStart m b : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * S + 4 * S ^ (3 / 4 : ℝ) ∧
      S - 4 * S ^ (3 / 4 : ℝ) < (Bins.binStart m (b + 1) : ℝ))

def comparisonPositions (S : ℝ) : Finset ℕ :=
  (Finset.range (⌊2 * S⌋₊ + 1)).filter (fun i =>
    S - 8 * S ^ (3 / 4 : ℝ) ≤ (i : ℝ) ∧
      (i : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * S + 8 * S ^ (3 / 4 : ℝ))

theorem positions_pool (registry : Registry) (m : ℕ) (hm : 1 ≤ m) (bins : Finset ℕ) :
    positions (pool registry m hm bins) = regionPositions m bins := by
  ext n
  constructor
  · intro hn
    obtain ⟨⟨b, i⟩, _, rfl⟩ := Finset.mem_map.mp hn
    apply Finset.mem_biUnion.mpr
    refine ⟨bins.orderEmbOfFin rfl b, bins.orderEmbOfFin_mem rfl b, ?_⟩
    have hi := i.isLt
    dsimp [capacity, pool] at hi
    change Bins.binStart m (bins.orderEmbOfFin rfl b) + i.val ∈ Finset.Ico _ _
    apply Finset.mem_Ico.mpr
    rw [Bins.binStart]
    omega
  · intro hn
    obtain ⟨b, hb, hnb⟩ := Finset.mem_biUnion.mp hn
    have hbRange : b ∈ Set.range (bins.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
    obtain ⟨c, rfl⟩ := hbRange
    have hbounds := Finset.mem_Ico.mp hnb
    have hi : n - Bins.binStart m (bins.orderEmbOfFin rfl c) < capacity (pool registry m hm bins) c := by
      dsimp [capacity, pool]
      rw [Bins.binStart] at hbounds
      omega
    apply Finset.mem_map.mpr
    refine ⟨⟨c, ⟨n - Bins.binStart m (bins.orderEmbOfFin rfl c), hi⟩⟩, Finset.mem_univ _, ?_⟩
    change Bins.binStart m (bins.orderEmbOfFin rfl c) + (n - Bins.binStart m (bins.orderEmbOfFin rfl c)) = n
    omega

/-- The central source interval is covered, including the initial cutoff at m. -/
theorem central_subset_working (m : ℕ) (hm : 1 ≤ m) (S : ℝ) (i : ℕ) (hmi : m ≤ i)
    (hlower : S - 4 * S ^ (3 / 4 : ℝ) ≤ (i : ℝ))
    (hupper : (i : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * S + 4 * S ^ (3 / 4 : ℝ)) :
    i ∈ regionPositions m (workingBins m S) := by
  obtain ⟨b, hb⟩ := Bins.exists_containing_bin m hm i hmi
  have hblow : b ≤ i := by have h := Bins.binStart_lower m hm b; omega
  have hbfloor : b ≤ ⌊(11 / 10 : ℝ) ^ (4 / 5 : ℝ) * S + 4 * S ^ (3 / 4 : ℝ)⌋₊ :=
    Nat.le_floor ((by exact_mod_cast hblow : (b : ℝ) ≤ i).trans hupper)
  have hbstart : (Bins.binStart m b : ℝ) ≤ i := by exact_mod_cast hb.1
  have hbend : (i : ℝ) < Bins.binStart m (b + 1) := by exact_mod_cast hb.2
  exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hbstart.trans hupper, hlower.trans_lt hbend⟩,
      Finset.mem_Ico.mpr hb⟩

theorem source_region_arithmetic (S : ℝ) (hS : (100 : ℝ) ^ 4 ≤ S) :
    0 < S ∧ 100 * S ^ (3 / 4 : ℝ) ≤ S ∧
      (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * S + 8 * S ^ (3 / 4 : ℝ) ≤ 2 * S := by
  have hs0 : 0 < S := lt_of_lt_of_le (by norm_num) hS
  have hroot : (100 : ℝ) ≤ S ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 100 ^ 4) hS (by norm_num : (0 : ℝ) ≤ 1 / 4)
    simpa only [Windows.fourth_root_fourth_power (by norm_num : (0 : ℝ) ≤ 100)] using h
  have hproduct : S ^ (1 / 4 : ℝ) * S ^ (3 / 4 : ℝ) = S := by
    rw [← Real.rpow_add hs0]; norm_num
  have hbound : 100 * S ^ (3 / 4 : ℝ) ≤ S := by
    have h := mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hs0.le (3 / 4 : ℝ))
    rwa [hproduct] at h
  have hB : (11 / 10 : ℝ) ^ (4 / 5 : ℝ) ≤ 11 / 10 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 11 / 10)
      (by norm_num : (4 / 5 : ℝ) ≤ 1)
  have hBs := mul_le_mul_of_nonneg_right hB hs0.le
  exact ⟨hs0, hbound, by linarith⟩

/-- Adding the intersecting complete bins costs only two further S^(3/4) margins. -/
theorem working_position_bounds (m : ℕ) (S : ℝ) (hS : (100 : ℝ) ^ 4 ≤ S)
    (i : ℕ) (hi : i ∈ regionPositions m (workingBins m S)) :
    S - 6 * S ^ (3 / 4 : ℝ) ≤ (i : ℝ) ∧
      (i : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * S + 6 * S ^ (3 / 4 : ℝ) := by
  obtain ⟨b, hb, hib⟩ := Finset.mem_biUnion.mp hi
  have hbin := (Finset.mem_filter.mp hb).2
  have hbounds := Finset.mem_Ico.mp hib
  have hs := source_region_arithmetic S hS
  have hp0 := Real.rpow_nonneg hs.1.le (3 / 4 : ℝ)
  have hstart : (Bins.binStart m b : ℝ) ≤ 2 * S := by linarith [hbin.1, hs.2.2]
  have hlength := Bins.binLength_bound S hs.1.le (Bins.binStart m b) hstart
  have hs1 : 1 ≤ S := (by norm_num : (1 : ℝ) ≤ 100 ^ 4).trans hS
  have hexp := Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num : (13 / 20 : ℝ) ≤ 3 / 4)
  have hi0 : (Bins.binStart m b : ℝ) ≤ i := by exact_mod_cast hbounds.1
  have hi1 : (i : ℝ) < (Bins.binStart m b : ℝ) + Bins.binLength (Bins.binStart m b) := by
    rw [Bins.binStart] at hbounds
    exact_mod_cast hbounds.2
  have hend := hbin.2
  rw [Bins.binStart, Nat.cast_add] at hend
  constructor <;> linarith

theorem working_subset_comparison (m : ℕ) (S : ℝ) (hS : (100 : ℝ) ^ 4 ≤ S) :
    regionPositions m (workingBins m S) ⊆ comparisonPositions S := by
  intro i hi
  have hb := working_position_bounds m S hS i hi
  have hs := source_region_arithmetic S hS
  have hp := Real.rpow_nonneg hs.1.le (3 / 4 : ℝ)
  have hiupper : (i : ℝ) ≤ 2 * S := by linarith [hs.2.2, hb.2]
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Nat.le_floor hiupper; omega),
    by constructor <;> linarith [hb.1, hb.2]⟩

/-- Every whole input window touching the working bins fits in one fixed wider
comparison set. No recursive enlargement by intersecting windows is used. -/
theorem source_window_subset_comparison (registry : Registry) (m : ℕ) (hm : 1 ≤ m)
    (S : ℝ) (hS : (100 : ℝ) ^ 4 ≤ S) (hvalid : registry.AllValid)
    (hsmall : ∀ key ∈ registry.registered, (registry.records key).height ≤ 1 / (40 : ℝ) ^ 4)
    (key : PieceId) (hkey : key ∈ sourceKeys registry m (workingBins m S)) :
    Windows.admissible (registry.records key).height ⊆ (↑(comparisonPositions S) : Set ℕ) := by
  obtain ⟨hregistered, b, hb, hcomplete⟩ := Finset.mem_filter.mp hkey
  have hjob := hvalid key hregistered
  have hj := Bins.complete_bin_start_in_window m hm _ hjob.2.2.2.1
    (Windows.admissible_finite hjob.1) b hcomplete
  have hjpos : Bins.binStart m b ∈ regionPositions m (workingBins m S) :=
    Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_Ico.mpr
      ⟨le_rfl, Bins.binStart_strictMono m hm (Nat.lt_succ_self b)⟩⟩
  have hbounds := working_position_bounds m S hS _ hjpos
  have hs := source_region_arithmetic S hS
  have hp0 := Real.rpow_nonneg hs.1.le (3 / 4 : ℝ)
  have hjupper : (Bins.binStart m b : ℝ) ≤ 2 * S := by linarith [hs.2.2, hbounds.2]
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg (Bins.binStart m b)) hjupper
    (by norm_num : (0 : ℝ) ≤ 3 / 4)
  rw [Real.mul_rpow (by norm_num) hs.1.le] at hpow
  have htwo : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (3 / 4 : ℝ) ≤ 1)
  have hspanbound := hpow.trans (mul_le_mul_of_nonneg_right htwo hp0)
  intro i hi
  have hspan := abs_le.mp (CausalBounds.admissible_index_span hjob.1 (hsmall key hregistered) hj hi)
  have hlow : S - 8 * S ^ (3 / 4 : ℝ) ≤ (i : ℝ) := by linarith [hspan.1, hbounds.1]
  have hup : (i : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * S + 8 * S ^ (3 / 4 : ℝ) := by
    linarith [hspan.2, hbounds.2]
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Nat.le_floor (hup.trans hs.2.2); omega), hlow, hup⟩

/-- Potentially positive jobs have their whole windows in the central interval,
so the once-selected working bins really satisfy the partial-pool coverage premise. -/
theorem working_positive_covered (registry : Registry) (m : ℕ) (hm : 1 ≤ m) (N : ℕ)
    (hvalid : registry.AllValid)
    (hscale : ∀ key ∈ registry.registered, (40 : ℝ) ^ 4 ≤ 1 / (registry.records key).height)
    (hinitial : ∀ key ∈ registry.registered, (m : ℝ) ≤ 1 / (registry.records key).height) :
    PartialPool.CoversPositiveJobs (pool registry m hm (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))) N := by
  let bins := workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))
  let P := pool registry m hm bins
  apply PartialPool.coversPositiveJobs_of_potential_windows P N
    (fun r => hscale _ (jobKey_registered registry m bins r))
  intro r hpotential
  obtain ⟨i, hi, hN⟩ := hpotential
  have hkey := jobKey_registered registry m bins r
  have hv := hvalid _ hkey
  have hs := hscale _ hkey
  have hsmall : jobHeight P r ≤ 1 / (40 : ℝ) ^ 4 := by
    rw [show jobHeight P r = (registry.records (jobKey registry m bins r)).height from pool_height registry m hm bins r]
    have hmul := (le_div_iff₀ hv.1).mp hs
    norm_num at hmul ⊢
    linarith
  have hb := Sources.full_window_in_source_envelope N i (jobHeight P r) hsmall hi hN
  intro j hj
  rw [positions_pool]
  apply central_subset_working m hm _ j
  · have hc := (Bins.window_indices_comparable (P.scale r) hs j hj).1
    have hmj := (hinitial _ hkey).trans hc
    exact_mod_cast hmj
  · exact (hb j hj).1
  · exact (hb j hj).2

/-- Concrete working bins and comparison positions discharge every source-region
condition. Only actual past reservation threshold checks remain as an input. -/
theorem eventually_actual_working_pool_valid (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) (S₀ : ℝ) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ horizon time sample,
      ∀ N : ℕ, (100 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ) → ∀ hm : 1 ≤ m,
      let registry := (ConstructionRuntime.run m horizon time sample).physical.registry
      (∀ i ∈ comparisonPositions ((N : ℝ) ^ (4 / 5 : ℝ)),
        registry.principalLoad i ≤ (85 / 100 : ℝ) ∧ registry.endpointLoad i ≤ (1 / 100 : ℝ)) →
      PartialPool.Valid (pool registry m hm (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))))
        N S₀ 16 6 (comparisonPositions ((N : ℝ) ^ (4 / 5 : ℝ))) := by
  obtain ⟨b, hb, hpool⟩ := eventually_run_pool_valid a ha haUpper S₀
  obtain ⟨c, hc, hinvariant⟩ := RuntimeGeometry.eventually_run_invariant a ha haUpper
  refine ⟨max b (max c (max AutomaticJobCreation.threshold (40 ^ 4))), hb.trans (le_max_left _ _), ?_⟩
  intro m hm horizon time sample N hS hm1
  dsimp only
  intro hinput
  have hbm : b ≤ m := (le_max_left _ _).trans hm
  have hcm : c ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hauto : AutomaticJobCreation.threshold ≤ m :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
  have hm40 : 40 ^ 4 ≤ m :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
  obtain ⟨invariant⟩ := hinvariant m hcm horizon time sample
  let registry := (ConstructionRuntime.run m horizon time sample).physical.registry
  have hscales := ConstructionRuntime.run_registered_scale hauto horizon time sample
    invariant.certificate.core.valid_records invariant.frame.creation_early
  have hscale : ∀ key ∈ registry.registered, (40 : ℝ) ^ 4 ≤ 1 / (registry.records key).height := by
    intro key hkey
    exact (by exact_mod_cast hm40 : (40 : ℝ) ^ 4 ≤ m).trans (hscales key hkey).2.2
  have hsmall : ∀ key ∈ registry.registered, (registry.records key).height ≤ 1 / (40 : ℝ) ^ 4 := by
    intro key hkey
    have hv := invariant.certificate.core.valid_records key hkey
    have hmul := (le_div_iff₀ hv.1).mp (hscale key hkey)
    norm_num at hmul ⊢
    linarith
  apply hpool m hbm horizon time sample (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))
    (comparisonPositions ((N : ℝ) ^ (4 / 5 : ℝ))) N 6 hm1
  · exact working_positive_covered registry m hm1 N invariant.certificate.core.valid_records hscale
      (fun key hkey => (hscales key hkey).2.2)
  · exact source_window_subset_comparison registry m hm1 _ hS invariant.certificate.core.valid_records hsmall
  · rw [positions_pool]
    exact working_subset_comparison m _ hS
  · intro i hi
    have hbound := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hspos := (source_region_arithmetic _ hS).1
    have hfloor := Nat.floor_le (show 0 ≤ 2 * (N : ℝ) ^ (4 / 5 : ℝ) by positivity)
    have hnat : (i : ℝ) ≤ ⌊2 * (N : ℝ) ^ (4 / 5 : ℝ)⌋₊ := by exact_mod_cast (show i ≤ _ by omega)
    exact hnat.trans hfloor
  · exact hinput
  · rw [positions_pool]
    exact working_position_bounds m _ hS

end
end TailPacking.ActualSourcePool
