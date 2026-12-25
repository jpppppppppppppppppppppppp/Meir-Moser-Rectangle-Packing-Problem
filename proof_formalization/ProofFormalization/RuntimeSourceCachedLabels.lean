import ProofFormalization.RuntimeCachedLabels
import ProofFormalization.SourceRegionFreeze

/-! The actual source freeze recovers the literal cached labels in every working bin. -/
namespace TailPacking.ActualSourcePool

open Set PackingState Scheduling ConstructionRuntime
noncomputable section
set_option maxHeartbeats 800000

theorem bin_pool_eq_of_sourceKeys {before after : Registry} (hpersist : Registry.Persists before after)
    (m : ℕ) (bins : Finset ℕ) (hkeys : sourceKeys after m bins = sourceKeys before m bins)
    (bin : ℕ) (hbin : bin ∈ bins) : BinRevelation.pool after m bin = BinRevelation.pool before m bin := by
  ext key
  constructor
  · intro hkey
    have hsource := ((mem_binPool_iff after m bins bin hbin key).mp hkey).1
    rw [hkeys] at hsource
    have hregistered := (Finset.mem_filter.mp hsource).1
    have hheight := (hpersist.2 key hregistered).2.1
    exact Finset.mem_filter.mpr ⟨hregistered, by simpa only [hheight] using (Finset.mem_filter.mp hkey).2⟩
  · intro hkey
    have hregistered := (Finset.mem_filter.mp hkey).1
    have hheight := (hpersist.2 key hregistered).2.1
    exact Finset.mem_filter.mpr ⟨hpersist.1 hregistered, by simpa only [hheight] using (Finset.mem_filter.mp hkey).2⟩

theorem eventually_source_cached_labels (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀, ∀ horizon first last N : ℕ, ∀ sample : AdaptiveQueries.Sample,
      first ≤ last → (1000 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ) →
      (run m horizon first sample).physical.cursor = PrincipalLedger.physicalFreezeIndex m N →
      ∀ bin ∈ workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)),
      bin ∈ (run m horizon last sample).cached → (run m horizon last sample).bad bin = none →
      ∃ hg : BinRevelation.Good (run m horizon first sample).physical.registry m bin (sampleQuotaMark sample),
        ∀ position : Fin (Bins.binLength (Bins.binStart m bin)),
          (run m horizon last sample).physical.labels (Bins.binStart m bin + position) =
            BinRevelation.labels (run m horizon first sample).physical.registry m bin
              (sampleQuotaMark sample) hg (sampleBinPermutation m bin sample) position := by
  obtain ⟨b, hb, hlabels⟩ := eventually_run_good_cached_labels_frozen a ha haUpper
  obtain ⟨c, _, hinvariant⟩ := RuntimeGeometry.eventually_run_invariant a ha haUpper
  refine ⟨max b c, hb.trans (le_max_left _ _), ?_⟩
  intro m hm horizon first last N sample horder hS hfreeze bin hbin hcached hgood
  have hbm := (le_max_left b c).trans hm
  have hcm := (le_max_right b c).trans hm
  have hm1 := hb.trans hbm
  obtain ⟨invariant⟩ := hinvariant m hcm horizon last sample
  apply hlabels m hbm horizon first last sample horder bin hcached hgood
  apply bin_pool_eq_of_sourceKeys (run_registry_persists m horizon sample horder) m _ _ bin hbin
  exact run_sourceKeys_frozen hm1 horizon first last sample horder N hS hfreeze
    invariant.certificate.core.valid_records invariant.frame.creation_early

end
end TailPacking.ActualSourcePool
