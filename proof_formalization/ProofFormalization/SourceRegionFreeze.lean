import ProofFormalization.SourceRegion
import ProofFormalization.RuntimePrincipalSupport

/-! The concrete source pool is fixed before any of its quota or permutation
coordinates can be queried. The initial empty-history boundary is explicit. -/
namespace TailPacking.ActualSourcePool

open Set PackingState Scheduling FixedPoolPrincipal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000

theorem source_endpoint_factor : (11 / 10 : ℝ) ^ (4 / 5 : ℝ) ≤ 109 / 100 := by
  apply le_of_pow_le_pow_left₀ (by norm_num : (5 : ℕ) ≠ 0) (by norm_num : (0 : ℝ) ≤ 109 / 100)
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 11 / 10)]
  norm_num

/-- Explicit buffers for the wider comparison set and the earliest source marks. -/
theorem source_region_bands (S : ℝ) (hS : (1000 : ℝ) ^ 4 ≤ S) :
    (98 / 100 : ℝ) * S ≤ S - 8 * S ^ (3 / 4 : ℝ) ∧
      (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * S + 8 * S ^ (3 / 4 : ℝ) ≤ (11 / 10 : ℝ) * S := by
  have hs0 : 0 < S := lt_of_lt_of_le (by norm_num) hS
  have hroot : (1000 : ℝ) ≤ S ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1000 ^ 4) hS (by norm_num : (0 : ℝ) ≤ 1 / 4)
    simpa only [Windows.fourth_root_fourth_power (by norm_num : (0 : ℝ) ≤ 1000)] using h
  have hproduct : S ^ (1 / 4 : ℝ) * S ^ (3 / 4 : ℝ) = S := by
    rw [← Real.rpow_add hs0]; norm_num
  have hbound : 1000 * S ^ (3 / 4 : ℝ) ≤ S := by
    have h := mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hs0.le (3 / 4 : ℝ))
    rwa [hproduct] at h
  have hB := mul_le_mul_of_nonneg_right source_endpoint_factor hs0.le
  constructor <;> linarith

theorem working_bin_start_bands (m : ℕ) (hm : 1 ≤ m) (S : ℝ)
    (hS : (1000 : ℝ) ^ 4 ≤ S) (b : ℕ) (hb : b ∈ workingBins m S) :
    (98 / 100 : ℝ) * S ≤ (Bins.binStart m b : ℝ) ∧
      (Bins.binStart m b : ℝ) ≤ (11 / 10 : ℝ) * S := by
  have hi : Bins.binStart m b ∈ regionPositions m (workingBins m S) :=
    Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_Ico.mpr
      ⟨le_rfl, Bins.binStart_strictMono m hm (Nat.lt_succ_self b)⟩⟩
  have hs100 : (100 : ℝ) ^ 4 ≤ S := (by norm_num : (100 : ℝ) ^ 4 ≤ 1000 ^ 4).trans hS
  have hx := working_position_bounds m S hs100 _ hi
  have hbands := source_region_bands S hS
  have hp0 := Real.rpow_nonneg (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1000 ^ 4) hS).le (3 / 4 : ℝ)
  constructor <;> linarith

/-- Every member of the complete actual source pool was created strictly before
its nominal freezing cursor, including jobs with zero principal output. -/
theorem sourceKeys_created_before (registry : Registry) (m : ℕ) (hm : 1 ≤ m)
    (S : ℝ) (hS : (1000 : ℝ) ^ 4 ≤ S) (hvalid : registry.AllValid)
    (hearly : registry.CreationEarly) (key : PieceId) (hkey : key ∈ sourceKeys registry m (workingBins m S)) :
    (registry.records key).created < ⌊(85 / 100 : ℝ) * S⌋₊ := by
  obtain ⟨hregistered, b, hb, hcomplete⟩ := Finset.mem_filter.mp hkey
  have hv := hvalid key hregistered
  have hj := Bins.complete_bin_start_in_window m hm _ hv.2.2.2.1 (Windows.admissible_finite hv.1) b hcomplete
  have hc := hearly key hregistered _ hj
  have hbnds := working_bin_start_bands m hm S hS b hb
  have hcreated : ((registry.records key).created : ℝ) ≤ (825 / 1000 : ℝ) * S := by linarith
  have hs100 : 100 ≤ S := (by norm_num : (100 : ℝ) ≤ 1000 ^ 4).trans hS
  exact (CausalBounds.nested_band_time_separation hs100 hcreated hbnds.1).1

/-- The entire actual source-key set is already present at the physical freeze.
All later registry growth leaves this working pool exactly unchanged. -/
theorem run_sourceKeys_frozen {m : ℕ} (hm : 1 ≤ m) (horizon first last : ℕ)
    (sample : AdaptiveQueries.Sample) (horder : first ≤ last) (N : ℕ)
    (hS : (1000 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ))
    (hfreeze : (ConstructionRuntime.run m horizon first sample).physical.cursor = PrincipalLedger.physicalFreezeIndex m N)
    (hvalid : (ConstructionRuntime.run m horizon last sample).physical.registry.AllValid)
    (hearly : (ConstructionRuntime.run m horizon last sample).physical.registry.CreationEarly) :
    sourceKeys (ConstructionRuntime.run m horizon last sample).physical.registry m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))) =
      sourceKeys (ConstructionRuntime.run m horizon first sample).physical.registry m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))) := by
  have hpersist := ConstructionRuntime.run_registry_persists m horizon sample horder
  ext key
  constructor
  · intro hkey
    have hc := sourceKeys_created_before _ m hm _ hS hvalid hearly key hkey
    have hnew := (Finset.mem_filter.mp hkey).1
    have hc' : ((ConstructionRuntime.run m horizon last sample).physical.registry.records key).created <
        (ConstructionRuntime.run m horizon first sample).physical.cursor := by
      rw [hfreeze]
      exact hc.trans_le (le_max_right _ _)
    have hold := ConstructionRuntime.run_registered_of_created_lt_cursor m horizon sample horder key hnew hc'
    apply Finset.mem_filter.mpr
    refine ⟨hold, ?_⟩
    have hs := (hpersist.2 key hold).2.1
    simpa only [hs] using (Finset.mem_filter.mp hkey).2
  · intro hkey
    have hold := (Finset.mem_filter.mp hkey).1
    apply Finset.mem_filter.mpr
    refine ⟨hpersist.1 hold, ?_⟩
    have hs := (hpersist.2 key hold).2.1
    simpa only [hs] using (Finset.mem_filter.mp hkey).2

/-- The earliest possible quota query for every selected job is later than the
nominal freeze, because its entire window is in the protected source band. -/
theorem source_quota_release_after (registry : Registry) (m : ℕ) (hm : 1 ≤ m)
    (S : ℝ) (hS : (1000 : ℝ) ^ 4 ≤ S) (hvalid : registry.AllValid)
    (hsmall : ∀ key ∈ registry.registered, (registry.records key).height ≤ 1 / (40 : ℝ) ^ 4)
    (key : PieceId) (hkey : key ∈ sourceKeys registry m (workingBins m S)) :
    ⌊(85 / 100 : ℝ) * S⌋₊ < ConstructionRuntime.quotaRelease m (registry.records key) := by
  have hsource := hkey
  obtain ⟨hregistered, b, hb, hcomplete⟩ := Finset.mem_filter.mp hkey
  have hne : (Bins.completeBins m (registry.records key).height).Nonempty := ⟨b, hcomplete⟩
  rw [ConstructionRuntime.quotaRelease, dif_pos hne]
  have hv := hvalid key hregistered
  have hj := Bins.complete_bin_start_in_window m hm _ hv.2.2.2.1 (Windows.admissible_finite hv.1)
    _ ((Bins.completeBins m (registry.records key).height).min'_mem hne)
  have hs100 : (100 : ℝ) ^ 4 ≤ S := (by norm_num : (100 : ℝ) ^ 4 ≤ 1000 ^ 4).trans hS
  have hcomp := source_window_subset_comparison registry m hm S hs100 hvalid hsmall key hsource hj
  change _ ∈ comparisonPositions S at hcomp
  have hbnd := (Finset.mem_filter.mp hcomp).2.1
  have hlower := (source_region_bands S hS).1.trans hbnd
  exact (CausalBounds.nested_band_time_separation
    ((by norm_num : (100 : ℝ) ≤ 1000 ^ 4).trans hS)
    (creation := 0) (by norm_num only [Nat.cast_zero]; have := (source_region_arithmetic S hs100).1; positivity) hlower).2

/-- Literal actual commands have not requested any business key in the source
pool at its first physical freeze. This includes cached requests, not merely raw reads. -/
theorem source_keys_unrequested {m : ℕ} (hm : 1 ≤ m) (horizon first N : ℕ)
    (sample : AdaptiveQueries.Sample) (hS : (1000 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ))
    (hfirst : SourceFreeze.FirstReached (PrincipalLedger.historyCursor m horizon)
      (PrincipalLedger.physicalFreezeIndex m N) first
      (AdaptiveQueries.history (PrincipalLedger.runtimePolicy m horizon) first sample))
    (hvalid : (ConstructionRuntime.run m horizon first sample).physical.registry.AllValid)
    (hsmall : ∀ key ∈ (ConstructionRuntime.run m horizon first sample).physical.registry.registered,
      ((ConstructionRuntime.run m horizon first sample).physical.registry.records key).height ≤ 1 / (40 : ℝ) ^ 4) :
    ∀ j < first, ∀ x,
      ConstructionRuntime.command (ConstructionRuntime.run m horizon j sample) ≠
        some (keys (ConstructionRuntime.run m horizon first sample).physical.registry m
          (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))) x) := by
  intro j hj x hcommand
  have hzero := hfirst.2 ⟨0, by omega⟩
  rw [SourceFreeze.historyPrefix_actual, PrincipalLedger.historyCursor_actual] at hzero
  change m < max m ⌊(85 / 100 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ)⌋₊ at hzero
  have hnominal : PrincipalLedger.physicalFreezeIndex m N =
      ⌊(85 / 100 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ)⌋₊ := by
    unfold PrincipalLedger.physicalFreezeIndex
    omega
  have hpast := hfirst.2 ⟨j, hj⟩
  rw [SourceFreeze.historyPrefix_actual, PrincipalLedger.historyCursor_actual, hnominal] at hpast
  change (ConstructionRuntime.run m horizon j sample).physical.cursor <
    ⌊(85 / 100 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ)⌋₊ at hpast
  cases x with
  | inl r =>
      have hrequest := ConstructionRuntime.run_quota_request_due hm sample _ hcommand
      have hheight := (ConstructionRuntime.run_registry_persists m horizon sample hj.le).2 _ hrequest.1
      have hrelease := source_quota_release_after _ m hm _ hS hvalid hsmall _
        (jobKey_mem _ m _ r)
      have heq : ConstructionRuntime.quotaRelease m
          ((ConstructionRuntime.run m horizon first sample).physical.registry.records
            (jobKey (ConstructionRuntime.run m horizon first sample).physical.registry m
              (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))) r)) =
        ConstructionRuntime.quotaRelease m
          ((ConstructionRuntime.run m horizon j sample).physical.registry.records
            (jobKey (ConstructionRuntime.run m horizon first sample).physical.registry m
              (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))) r)) := by
        unfold ConstructionRuntime.quotaRelease
        rw [hheight.2.1]
      rw [heq] at hrelease
      exact (not_lt_of_ge (hrelease.trans_le hrequest.2).le) hpast
  | inr b =>
      have hrequest := ConstructionRuntime.run_permutation_request_due hm sample _ hcommand
      have hbands := working_bin_start_bands m hm _ hS _
        ((workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))).orderEmbOfFin_mem rfl b)
      have htime := (CausalBounds.nested_band_time_separation
        ((by norm_num : (100 : ℝ) ≤ 1000 ^ 4).trans hS)
        (creation := 0) (by norm_num only [Nat.cast_zero]; positivity) hbands.1).2
      exact (not_lt_of_ge (htime.trans_le hrequest).le) hpast

/-- Uniform actual-run source freezing: all keys are unread and the complete
source pool remains fixed at every later query step, even if the run later fails. -/
theorem eventually_source_freeze_properties (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ (horizon first : ℕ) (sample : AdaptiveQueries.Sample) (N : ℕ),
      (1000 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ) →
      SourceFreeze.FirstReached (PrincipalLedger.historyCursor m horizon)
        (PrincipalLedger.physicalFreezeIndex m N) first
        (AdaptiveQueries.history (PrincipalLedger.runtimePolicy m horizon) first sample) →
      (∀ j < first, ∀ x,
        ConstructionRuntime.command (ConstructionRuntime.run m horizon j sample) ≠
          some (keys (ConstructionRuntime.run m horizon first sample).physical.registry m
            (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))) x)) ∧
      (∀ last, first ≤ last →
        sourceKeys (ConstructionRuntime.run m horizon last sample).physical.registry m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))) =
          sourceKeys (ConstructionRuntime.run m horizon first sample).physical.registry m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))) := by
  obtain ⟨b, hb, hinvariant⟩ := RuntimeGeometry.eventually_run_invariant a ha haUpper
  refine ⟨max b (max AutomaticJobCreation.threshold (40 ^ 4)), hb.trans (le_max_left _ _), ?_⟩
  intro m hm horizon first sample N hS hfirst
  have hbm : b ≤ m := (le_max_left _ _).trans hm
  have hm1 := hb.trans hbm
  have hauto : AutomaticJobCreation.threshold ≤ m :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hm40 : 40 ^ 4 ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  obtain ⟨invariant⟩ := hinvariant m hbm horizon first sample
  have hfreeze : (ConstructionRuntime.run m horizon first sample).physical.cursor = PrincipalLedger.physicalFreezeIndex m N :=
    SourceFreeze.FirstReached.cursor_eq hfirst (le_max_left _ _)
      (fun j => (ConstructionRuntime.run_cursor_step m horizon j sample).2)
  constructor
  · apply source_keys_unrequested hm1 horizon first N sample hS hfirst invariant.certificate.core.valid_records
    intro key hkey
    have hv := invariant.certificate.core.valid_records key hkey
    have hs := ConstructionRuntime.run_registered_scale hauto horizon first sample
      invariant.certificate.core.valid_records invariant.frame.creation_early key hkey
    have hscale : (40 : ℝ) ^ 4 ≤ 1 / ((ConstructionRuntime.run m horizon first sample).physical.registry.records key).height :=
      (by exact_mod_cast hm40 : (40 : ℝ) ^ 4 ≤ m).trans hs.2.2
    have hmul := (le_div_iff₀ hv.1).mp hscale
    norm_num at hmul ⊢
    linarith
  · intro last hlast
    obtain ⟨later⟩ := hinvariant m hbm horizon last sample
    exact run_sourceKeys_frozen hm1 horizon first last sample hlast N hS hfreeze
      later.certificate.core.valid_records later.frame.creation_early

end
end TailPacking.ActualSourcePool
