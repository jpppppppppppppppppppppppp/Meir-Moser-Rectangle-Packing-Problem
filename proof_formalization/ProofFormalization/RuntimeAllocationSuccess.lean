import ProofFormalization.RuntimeCertificateHistory

/-! Literal final assignments have the intended demand, by the real earlier
bin revelations, shared marks, and absence of late pool contributors. -/

namespace TailPacking.ConstructionRuntime

open PackingState Scheduling

noncomputable section

theorem run_good_bin_assigned_card {m : ℕ} (hm : 1 ≤ m) (horizon time : ℕ)
    (sample : AdaptiveQueries.Sample) (bin : ℕ) (hlarge : 7 ≤ Bins.binStart m bin)
    (hbin : bin ∈ (run m horizon time sample).cached)
    (hgood : (run m horizon time sample).bad bin = none)
    (hearly : (run m horizon time sample).physical.registry.CreationEarly)
    (hvalid : (run m horizon time sample).physical.registry.AllValid)
    (key : PieceId) (hkey : key ∈ BinRevelation.pool (run m horizon time sample).physical.registry m bin) :
    (ActualJobAllocation.binAssignedIndices (run m horizon time sample).physical.labels m bin key).card =
      ActualJobAllocation.jobQuota m ((run m horizon time sample).physical.registry.records key)
        (sampleQuotaMark sample key) bin := by
  obtain ⟨previous, hprevious, hphase, hcurrent, hquotaGood⟩ :=
    run_good_cached_origin m horizon time sample bin hbin hgood
  have hwork := run_binWork hm horizon previous sample (Or.inr hphase)
  have hdue : CausalBounds.revealTime (Bins.binStart m bin) ≤
      (run m horizon previous sample).physical.cursor := by simpa only [hcurrent] using hwork.1
  have hpool := run_pool_frozen_after_due hm horizon sample hprevious.le hlarge hdue hearly hvalid
  have hkeyPrevious : key ∈ BinRevelation.pool (run m horizon previous sample).physical.registry m bin :=
    hpool ▸ hkey
  have hkeySnapshot : key ∈ BinRevelation.pool (run m horizon previous sample).poolRegistry m
      (run m horizon previous sample).currentBin := by simpa only [hwork.2.1, hcurrent] using hkeyPrevious
  have hcard := run_after_permutation_assigned_card hphase hquotaGood key hkeySnapshot
  have hcached : bin ∈ (run m horizon (previous + 1) sample).cached := by
    simpa only [hcurrent] using run_after_permutation_cached hphase
  have hlabels := run_binAssignedIndices_eq hm horizon sample (Nat.succ_le_of_lt hprevious) hcached key
  rw [hlabels]
  have hpersist := run_registry_persists m horizon sample hprevious.le
  rw [hpersist.quota_eq m bin key (Finset.mem_filter.mp hkeyPrevious).1]
  simpa only [hwork.2.1, hcurrent] using hcard

/-- The quota total is not postulated: it follows by summing the earlier
per-bin counts, all of which use the same actual random job coordinate. -/
theorem run_good_assignment_card {m : ℕ} (hm : 7 ≤ m) (horizon time : ℕ)
    (sample : AdaptiveQueries.Sample)
    (hearly : (run m horizon time sample).physical.registry.CreationEarly)
    (hvalid : (run m horizon time sample).physical.registry.AllValid)
    (key : PieceId) (hkey : key ∈ (run m horizon time sample).physical.registry.registered)
    (hretained : (Bins.retainedWindow m
      ((run m horizon time sample).physical.registry.records key).height).Nonempty)
    (hbins : ∀ bin ∈ Bins.completeBins m ((run m horizon time sample).physical.registry.records key).height,
      bin ∈ (run m horizon time sample).cached ∧ (run m horizon time sample).bad bin = none) :
    (ActualJobAllocation.assignment (run m horizon time sample).physical.labels m
      ((run m horizon time sample).physical.registry.records key) key).card =
        ((run m horizon time sample).physical.registry.records key).demand := by
  have hm1 : 1 ≤ m := by omega
  apply ActualJobAllocation.assignment_card_of_bin_counts _ m hm1 _ key (sampleQuotaMark sample key)
    hretained (sampleQuotaMark_mem sample key)
  intro bin hbin
  have hlarge : 7 ≤ Bins.binStart m bin := by have := Bins.binStart_lower m hm1 bin; omega
  exact run_good_bin_assigned_card hm1 horizon time sample bin hlarge (hbins bin hbin).1
    (hbins bin hbin).2 hearly hvalid key (Finset.mem_filter.mpr ⟨hkey, hbin⟩)

theorem run_required_bins_assignment_card {m : ℕ} (hm : 7 ≤ m) (horizon time : ℕ)
    (sample : AdaptiveQueries.Sample)
    (hearly : (run m horizon time sample).physical.registry.CreationEarly)
    (hvalid : (run m horizon time sample).physical.registry.AllValid)
    (key : PieceId) (hkey : key ∈ (run m horizon time sample).physical.registry.registered)
    (hretained : (Bins.retainedWindow m
      ((run m horizon time sample).physical.registry.records key).height).Nonempty)
    (hbins : requiredBinFailure (run m horizon time sample)
      (Bins.completeBins m ((run m horizon time sample).physical.registry.records key).height) = none) :
    (ActualJobAllocation.assignment (run m horizon time sample).physical.labels m
      ((run m horizon time sample).physical.registry.records key) key).card =
        ((run m horizon time sample).physical.registry.records key).demand := by
  exact run_good_assignment_card hm horizon time sample hearly hvalid key hkey hretained
    ((requiredBinFailure_none_iff _ _).mp hbins)

end

end TailPacking.ConstructionRuntime
