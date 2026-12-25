import ProofFormalization.RuntimeBinCapacity
import ProofFormalization.PhysicalFreeze

/-! The actual bin input pool is frozen before any of its shared quota marks is read. -/

namespace TailPacking.ConstructionRuntime

open Set PackingState Scheduling

noncomputable section

def binFreezeTime (start : ℕ) : ℕ := ⌊(4 / 5 : ℝ) * start⌋₊

theorem early_creation_lt_bin_freeze {start created : ℕ} (hlarge : 20 ≤ start)
    (hearly : (created : ℝ) ≤ (3 / 4 : ℝ) * start) : created < binFreezeTime start := by
  have hstart : (20 : ℝ) ≤ start := by exact_mod_cast hlarge
  have hnext : ((created + 1 : ℕ) : ℝ) ≤ (4 / 5 : ℝ) * start := by
    push_cast
    linarith
  have hfloor : created + 1 ≤ binFreezeTime start := Nat.le_floor hnext
  omega

theorem early_creation_lt_freeze_cursor {m bin cursor : ℕ} (hm : 1 ≤ m)
    (hlarge : 20 ≤ Bins.binStart m bin)
    (hreaches : binFreezeTime (Bins.binStart m bin) ≤ cursor)
    {registry : Registry} (hearly : registry.CreationEarly) (hvalid : registry.AllValid)
    (key : PieceId) (hkey : key ∈ BinRevelation.pool registry m bin) :
    (registry.records key).created < cursor := by
  have hp := Finset.mem_filter.mp hkey
  have hv := hvalid key hp.1
  have hi := Bins.complete_bin_start_in_window m hm _ hv.2.2.2.1
    (Windows.admissible_finite hv.1) bin hp.2
  exact (early_creation_lt_bin_freeze hlarge (hearly key hp.1 _ hi)).trans_le hreaches

/-- Even records created after the freeze query cannot enter this bin's complete-window pool. -/
theorem run_pool_frozen_after_freeze {m : ℕ} (hm : 1 ≤ m) (horizon : ℕ)
    (sample : AdaptiveQueries.Sample) {first last bin : ℕ} (horder : first ≤ last)
    (hlarge : 20 ≤ Bins.binStart m bin)
    (hreaches : binFreezeTime (Bins.binStart m bin) ≤ (run m horizon first sample).physical.cursor)
    (hearly : (run m horizon last sample).physical.registry.CreationEarly)
    (hvalid : (run m horizon last sample).physical.registry.AllValid) :
    BinRevelation.pool (run m horizon last sample).physical.registry m bin =
      BinRevelation.pool (run m horizon first sample).physical.registry m bin := by
  classical
  have hpersist := run_registry_persists m horizon sample horder
  ext key
  constructor
  · intro hkey
    have hc := early_creation_lt_freeze_cursor hm hlarge hreaches hearly hvalid key hkey
    have hr := run_registered_of_created_lt_cursor m horizon sample horder key
      (Finset.mem_filter.mp hkey).1 hc
    have hh := (hpersist.2 key hr).2.1
    exact Finset.mem_filter.mpr ⟨hr, by simpa only [hh] using (Finset.mem_filter.mp hkey).2⟩
  · intro hkey
    have hp := Finset.mem_filter.mp hkey
    have hh := (hpersist.2 key hp.1).2.1
    exact Finset.mem_filter.mpr ⟨hpersist.1 hp.1, by simpa only [hh] using hp.2⟩

/-- Every bin in a given job's window is still unrevealed at the earlier freeze
of any other complete bin in that window. Integer floors are included. -/
theorem quotaRelease_after_bin_freeze {m bin : ℕ} (hm : 1 ≤ m) (job : JobRecord)
    (hvalid : job.Valid) (hsmall : job.height ≤ 1 / (40 : ℝ) ^ 4)
    (hbin : bin ∈ Bins.completeBins m job.height)
    (hround : (9 / 10 : ℝ) * (Bins.binStart m bin : ℝ) ^ (3 / 4 : ℝ) + 1 <
      (1 / 10 : ℝ) * Bins.binStart m bin) :
    binFreezeTime (Bins.binStart m bin) < quotaRelease m job := by
  have hnonempty : (Bins.completeBins m job.height).Nonempty := ⟨bin, hbin⟩
  let first := (Bins.completeBins m job.height).min' hnonempty
  have hfirst : first ∈ Bins.completeBins m job.height := Finset.min'_mem _ _
  have hi := Bins.complete_bin_start_in_window m hm _ hvalid.2.2.2.1
    (Windows.admissible_finite hvalid.1) bin hbin
  have hj := Bins.complete_bin_start_in_window m hm _ hvalid.2.2.2.1
    (Windows.admissible_finite hvalid.1) first hfirst
  have hspan := (abs_le.mp (CausalBounds.admissible_index_span hvalid.1 hsmall hi hj)).1
  have hfloor : (binFreezeTime (Bins.binStart m bin) : ℝ) ≤
      (4 / 5 : ℝ) * Bins.binStart m bin := Nat.floor_le (by positivity)
  have hnext : ((binFreezeTime (Bins.binStart m bin) + 1 : ℕ) : ℝ) ≤
      (9 / 10 : ℝ) * Bins.binStart m first := by
    push_cast
    linarith
  have hnat : binFreezeTime (Bins.binStart m bin) + 1 ≤
      CausalBounds.revealTime (Bins.binStart m first) := Nat.le_floor hnext
  simpa only [quotaRelease, dif_pos hnonempty, first] using (show
    binFreezeTime (Bins.binStart m bin) < CausalBounds.revealTime (Bins.binStart m first) by omega)

/-- This uses the actual command history, including requests for earlier bins
that share the very same quota mark. -/
theorem run_bin_pool_quota_unrequested {m : ℕ} (hm : 1 ≤ m) (horizon time : ℕ)
    (sample : AdaptiveQueries.Sample) (bin : ℕ)
    (hvalid : (run m horizon time sample).physical.registry.AllValid)
    (hsmall : ∀ key ∈ (run m horizon time sample).physical.registry.registered,
      ((run m horizon time sample).physical.registry.records key).height ≤ 1 / (40 : ℝ) ^ 4)
    (hround : (9 / 10 : ℝ) * (Bins.binStart m bin : ℝ) ^ (3 / 4 : ℝ) + 1 <
      (1 / 10 : ℝ) * Bins.binStart m bin)
    (hpast : ∀ previous < time, (run m horizon previous sample).physical.cursor <
      binFreezeTime (Bins.binStart m bin)) :
    ∀ key ∈ BinRevelation.pool (run m horizon time sample).physical.registry m bin,
      ∀ previous < time, command (run m horizon previous sample) ≠ some (RuntimeKeys.quota key) := by
  intro key hkey previous hprevious hrequest
  have hp := Finset.mem_filter.mp hkey
  have hdue := run_quota_request_due hm sample key hrequest
  have hpersist := run_registry_persists m horizon sample hprevious.le
  have hh := (hpersist.2 key hdue.1).2.1
  have hrelease : quotaRelease m ((run m horizon previous sample).physical.registry.records key) =
      quotaRelease m ((run m horizon time sample).physical.registry.records key) := by
    unfold quotaRelease
    rw [hh]
  have hfuture := quotaRelease_after_bin_freeze hm _ (hvalid key hp.1) (hsmall key hp.1) hp.2 hround
  rw [hrelease] at hdue
  exact (not_lt_of_ge (hfuture.le.trans hdue.2)) (hpast previous hprevious)

/-- All geometry and all asymptotic side conditions are derived from the actual
initialized runtime. No successful-run event or independent-mark premise occurs. -/
theorem eventually_runtime_bin_freeze :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m, m₀ ≤ m → ∀ horizon time sample bin,
      (∀ last, time ≤ last →
        binFreezeTime (Bins.binStart m bin) ≤ (run m horizon time sample).physical.cursor →
        BinRevelation.pool (run m horizon last sample).physical.registry m bin =
          BinRevelation.pool (run m horizon time sample).physical.registry m bin) ∧
      ((∀ previous < time, (run m horizon previous sample).physical.cursor <
          binFreezeTime (Bins.binStart m bin)) →
        ∀ key ∈ BinRevelation.pool (run m horizon time sample).physical.registry m bin,
          ∀ previous < time, command (run m horizon previous sample) ≠ some (RuntimeKeys.quota key)) := by
  obtain ⟨g, hg, hgeometry⟩ := RuntimeGeometry.eventually_run_invariant (1 / 10) (by norm_num) (by norm_num)
  obtain ⟨r, hr, hround⟩ := CausalBounds.eventually_sublinear_with_rounding
    (9 / 10 : ℝ) (3 / 4 : ℝ) (by norm_num) (epsilon := 1 / 10) (by norm_num)
  refine ⟨max (max g r) (max AutomaticJobCreation.threshold (40 ^ 4)), ?_, ?_⟩
  · exact hg.trans ((le_max_left _ _).trans (le_max_left _ _))
  intro m hm horizon time sample bin
  have hmg : g ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have hmr : r ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  have hauto : AutomaticJobCreation.threshold ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have h40 : 40 ^ 4 ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  have hm1 : 1 ≤ m := hg.trans hmg
  have hlarge : 20 ≤ Bins.binStart m bin :=
    (show 20 ≤ m by omega).trans ((Nat.le_add_right m bin).trans (Bins.binStart_lower m hm1 bin))
  obtain ⟨invariant⟩ := hgeometry m hmg horizon time sample
  constructor
  · intro last horder hreaches
    obtain ⟨later⟩ := hgeometry m hmg horizon last sample
    exact run_pool_frozen_after_freeze hm1 horizon sample horder hlarge hreaches
      later.frame.creation_early later.certificate.core.valid_records
  · apply run_bin_pool_quota_unrequested hm1 horizon time sample bin invariant.certificate.core.valid_records
    · intro key hkey
      have hscale := (run_registered_scale hauto horizon time sample invariant.certificate.core.valid_records
        invariant.frame.creation_early key hkey).1
      have hpositive := (invariant.certificate.core.valid_records key hkey).1
      have hreal : ((40 : ℝ) ^ 4) ≤ m := by exact_mod_cast h40
      have hmul := mul_le_mul_of_nonneg_right hreal hpositive.le
      norm_num at hmul ⊢
      nlinarith
    · exact hround _ (hmr.trans ((Nat.le_add_right m bin).trans (Bins.binStart_lower m hm1 bin)))

end

end TailPacking.ConstructionRuntime
