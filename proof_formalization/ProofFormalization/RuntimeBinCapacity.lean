import ProofFormalization.RegistrySmallHeights
import ProofFormalization.BernsteinBins
import ProofFormalization.RuntimeInvariant

/-! Bernstein's bin bound for the literal registered pool and actual quotas. -/

namespace TailPacking.ConstructionRuntime

open PackingState Scheduling MeasureTheory

noncomputable section

theorem inputFailure_none_loads {registry : Registry} {m bin : ℕ}
    (h : inputFailure registry m bin = none) {i : ℕ} (hi : i ∈ LabelLedger.indices m bin) :
    registry.principalLoad i ≤ (85 / 100 : ℝ) ∧ registry.endpointLoad i ≤ (1 / 100 : ℝ) := by
  classical
  by_contra hbad
  have hne : ((LabelLedger.indices m bin).filter (fun i =>
      ¬ (registry.principalLoad i ≤ (85 / 100 : ℝ) ∧ registry.endpointLoad i ≤ (1 / 100 : ℝ)))).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨hi, hbad⟩⟩
  simp only [inputFailure, dif_pos hne] at h
  cases h

theorem sum_fractionalLoad_eq (registry : Registry) (hjobs : registry.JobsOnly) (N : ℕ) :
    (∑ key ∈ registry.registered, Jobs.fractionalLoad N (registry.records key).width (registry.records key).height) =
      registry.principalLoad N + registry.endpointLoad N := by
  rw [Registry.principalLoad, Registry.endpointLoad, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro key hkey
  have hjob := hjobs key hkey
  cases key <;> simp_all [PieceId.IsJob]

theorem pool_fractionalLoad_le (registry : Registry) (hjobs : registry.JobsOnly) (m bin N : ℕ) :
    (∑ key ∈ BinRevelation.pool registry m bin,
      Jobs.fractionalLoad N (registry.records key).width (registry.records key).height) ≤
        registry.principalLoad N + registry.endpointLoad N := by
  rw [← sum_fractionalLoad_eq registry hjobs N]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun key _ _ => Jobs.fractionalLoad_nonneg _ _ _)

def poolJob (registry : Registry) (m bin : ℕ) (j : Fin (BinRevelation.pool registry m bin).card) : PieceId :=
  ((BinRevelation.pool registry m bin).equivFin.symm j).val

theorem poolJob_mem (registry : Registry) (m bin : ℕ) (j : Fin (BinRevelation.pool registry m bin).card) :
    poolJob registry m bin j ∈ BinRevelation.pool registry m bin :=
  ((BinRevelation.pool registry m bin).equivFin.symm j).property

theorem sum_poolJob (registry : Registry) (m bin : ℕ) (f : PieceId → ℝ) :
    (∑ j, f (poolJob registry m bin j)) = ∑ key ∈ BinRevelation.pool registry m bin, f key := by
  change (∑ j, (fun key : ↥(BinRevelation.pool registry m bin) => f key.val)
    ((BinRevelation.pool registry m bin).equivFin.symm j)) = _
  exact ((BinRevelation.pool registry m bin).equivFin.symm.sum_comp
    (fun key : ↥(BinRevelation.pool registry m bin) => f key.val)).trans (Finset.sum_attach _ _)

def poolQuotaTotal (registry : Registry) (m bin : ℕ)
    (marks : Fin (BinRevelation.pool registry m bin).card → ℝ) : ℝ :=
  ∑ j, (ActualJobAllocation.jobQuota m (registry.records (poolJob registry m bin j)) (marks j) bin : ℝ)

def actualBinRate : ℝ := (1 / 40 : ℝ) ^ 2 / (4 * (160 * 16 + 1) * (53 / 60 : ℝ))

theorem actualBinRate_pos : 0 < actualBinRate := by norm_num [actualBinRate]

/-- This is a fixed-pool probability statement. The registry is the genuine
runtime data; conditioning on a random history requires the unread-pool bridge. -/
theorem eventually_registry_bin_capacity :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m, m₀ ≤ m → ∀ (registry : Registry) (bin : ℕ),
      registry.AllValid → registry.JobsOnly → registry.NaturalWidths →
      (∀ key ∈ registry.registered, (m : ℝ) ≤ 1 / (registry.records key).height) →
      (∀ key ∈ registry.registered, (registry.records key).height ≤ 1) →
      inputFailure registry m bin = none →
      (Concentration.uniformMarks (BinRevelation.pool registry m bin).card).real
        {marks | (9 / 10 : ℝ) * Bins.binLength (Bins.binStart m bin) ≤ poolQuotaTotal registry m bin marks} ≤
          Real.exp (-actualBinRate * (Bins.binStart m bin : ℝ) ^ (11 / 20 : ℝ)) := by
  classical
  obtain ⟨m₀, hcapacity⟩ := BernsteinBins.eventually_actual_bin_capacity 16 (by norm_num)
  refine ⟨max 1 m₀, le_max_left _ _, ?_⟩
  intro m hm registry bin hvalid hjobs hwidth hscale hsmall hinput
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  let job := fun j : Fin (BinRevelation.pool registry m bin).card => registry.records (poolJob registry m bin j)
  let scales := fun j => 1 / (job j).height
  let reserves := fun j => Jobs.endpointReserve (job j).height
  let before := fun j => WholeQuotas.prefixLength (ActualJobAllocation.retainedBinLength m (job j)) bin
  have hmember (j : Fin (BinRevelation.pool registry m bin).card) :=
    Finset.mem_filter.mp (poolJob_mem registry m bin j)
  have hheight (j : Fin (BinRevelation.pool registry m bin).card) : 1 / scales j = (job j).height := by
    dsimp [scales]
    exact one_div_one_div _
  have hdemand (j : Fin (BinRevelation.pool registry m bin).card) :
      BernsteinBins.rowJobDemand (scales j) (job j).width (reserves j) = (job j).demand := by
    simp only [BernsteinBins.rowJobDemand, hheight, reserves, JobRecord.demand,
      Jobs.jobDemand, Jobs.maximumWidth, Jobs.windowFirst, Windows.largestAdmissibleWidth]
  have hlength : 0 < Bins.binLength (Bins.binStart m bin) :=
    Bins.binLength_pos _ (by have := Bins.binStart_lower m hm1 bin; omega)
  have hstart : Bins.binStart m bin ∈ LabelLedger.indices m bin := by
    simp only [LabelLedger.indices, Finset.mem_Ico, Bins.binStart, le_refl, true_and]
    omega
  have hloads := inputFailure_none_loads hinput hstart
  have hload : (∑ j, ((job j).demand : ℝ) / (Windows.admissible (job j).height).ncard) ≤ (43 / 50 : ℝ) := by
    have heach (j : Fin (BinRevelation.pool registry m bin).card) :
        ((job j).demand : ℝ) / (Windows.admissible (job j).height).ncard =
          Jobs.fractionalLoad (Bins.binStart m bin) (job j).width (job j).height := by
      have hv := hvalid _ (hmember j).1
      have hi := Bins.complete_bin_start_in_window m hm1 _ hv.2.2.2.1
        (Windows.admissible_finite hv.1) bin (hmember j).2
      change Bins.binStart m bin ∈ Windows.admissible (job j).height at hi
      simp only [Jobs.fractionalLoad, if_pos hi, JobRecord.demand, Jobs.windowLength]
    simp_rw [heach]
    change (∑ j, Jobs.fractionalLoad (Bins.binStart m bin) (registry.records (poolJob registry m bin j)).width
      (registry.records (poolJob registry m bin j)).height) ≤ _
    rw [sum_poolJob registry m bin (fun key => Jobs.fractionalLoad (Bins.binStart m bin)
      (registry.records key).width (registry.records key).height)]
    have h := pool_fractionalLoad_le registry hjobs m bin (Bins.binStart m bin)
    linarith [hloads.1, hloads.2]
  have htail := hcapacity m ((le_max_right _ _).trans hm) bin _ scales (fun j => (job j).width) reserves before
    (fun j => hscale _ (hmember j).1)
    (fun j => mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)
      (Real.rpow_nonneg (hvalid _ (hmember j).1).1.le _))
    (fun j => JobRecord.reserve_le_width_of_height_le_one (hvalid _ (hmember j).1) (hsmall _ (hmember j).1))
    (fun j => by rw [hheight]; exact hwidth _ (hmember j).1)
    (fun j => by rw [hheight]; exact (hmember j).2)
    (by simp only [hheight, hdemand]; exact hload)
  have hquota (j : Fin (BinRevelation.pool registry m bin).card) (mark : ℝ) :
      (Bins.quotaAtLengths (BernsteinBins.rowJobDemand (scales j) (job j).width (reserves j))
        (Bins.binLength (Bins.binStart m bin)) (Bins.retainedWindow m (1 / scales j)).card
        (before j) mark : ℝ) = (ActualJobAllocation.jobQuota m (job j) mark bin : ℝ) := by
    have h := congrArg (fun q : ℤ => (q : ℝ))
      (ActualJobAllocation.jobQuota_cast_eq_quotaAtLengths m (job j) mark bin)
    simp only [Int.cast_natCast] at h
    rw [ActualJobAllocation.retainedBinLength, if_pos (hmember j).2] at h
    simpa only [hdemand, hheight, before] using h.symm
  simpa only [hquota, poolQuotaTotal, job, actualBinRate] using htail


theorem poolQuotaTotal_eq_occupancy (registry : Registry) (m bin : ℕ) (marks : PieceId → ℝ) :
    poolQuotaTotal registry m bin (fun j => marks (poolJob registry m bin j)) =
      (BinRevelation.occupancy registry m bin marks : ℝ) := by
  unfold poolQuotaTotal
  rw [sum_poolJob registry m bin (fun key =>
    (ActualJobAllocation.jobQuota m (registry.records key) (marks key) bin : ℝ))]
  simp only [BinRevelation.occupancy, BinRevelation.quota, Nat.cast_sum]

/-- For the actual program, every geometric premise of the fixed-pool
Bernstein theorem follows from the initialized complete runtime invariant. -/
theorem eventually_run_fixed_bin_capacity :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m, m₀ ≤ m → ∀ horizon time sample bin,
      inputFailure (run m horizon time sample).physical.registry m bin = none →
      (Concentration.uniformMarks (BinRevelation.pool (run m horizon time sample).physical.registry m bin).card).real
        {marks | (9 / 10 : ℝ) * Bins.binLength (Bins.binStart m bin) ≤
          poolQuotaTotal (run m horizon time sample).physical.registry m bin marks} ≤
        Real.exp (-actualBinRate * (Bins.binStart m bin : ℝ) ^ (11 / 20 : ℝ)) := by
  obtain ⟨c, hc, hcapacity⟩ := eventually_registry_bin_capacity
  obtain ⟨g, hg, hgeometry⟩ := RuntimeGeometry.eventually_run_invariant (1 / 10) (by norm_num) (by norm_num)
  refine ⟨max c (max g AutomaticJobCreation.threshold), hc.trans (le_max_left _ _), ?_⟩
  intro m hm horizon time sample bin hinput
  have hmc : c ≤ m := (le_max_left _ _).trans hm
  have hmg : g ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hauto : AutomaticJobCreation.threshold ≤ m :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  obtain ⟨invariant⟩ := hgeometry m hmg horizon time sample
  have hnatural := run_naturalWidths m horizon time sample (fun previous _ => by
    obtain ⟨earlier⟩ := hgeometry m hmg horizon previous sample
    exact earlier.certificate.core.job_geometry)
  apply hcapacity m hmc _ bin invariant.certificate.core.valid_records invariant.certificate.core.jobs_only hnatural
  · intro key hkey
    exact (run_registered_scale hauto horizon time sample invariant.certificate.core.valid_records
      invariant.frame.creation_early key hkey).2.2
  · intro key hkey
    exact (run_registered_scale hauto horizon time sample invariant.certificate.core.valid_records
      invariant.frame.creation_early key hkey).2.1
  · exact hinput

end

end TailPacking.ConstructionRuntime
