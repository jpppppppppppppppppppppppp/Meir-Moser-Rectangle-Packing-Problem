import ProofFormalization.RuntimeAllocationSuccess
import ProofFormalization.RuntimeBinPersistence

/-! Real cached labels retain the exact bin permutation and frozen quota data. -/
namespace TailPacking.BinRevelation

open PackingState Scheduling
noncomputable section

def poolLabels (keys : Finset PieceId) (quotas : PieceId → ℕ) (capacity : ℕ)
    (hcapacity : (∑ key : ↥keys, quotas key) ≤ capacity)
    (permutation : Equiv.Perm (Fin capacity)) (position : Fin capacity) : IndexLabel :=
  LabelLedger.inheritedLabel
    ((BinLabels.owner (fun key : ↥keys => quotas key) capacity hcapacity permutation position).map Subtype.val)

theorem poolLabels_congr {left right : Finset PieceId} (hp : left = right)
    (ql qr : PieceId → ℕ) (hq : ∀ key ∈ left, ql key = qr key)
    (capacity : ℕ) (hl : (∑ key : ↥left, ql key) ≤ capacity)
    (hr : (∑ key : ↥right, qr key) ≤ capacity)
    (permutation : Equiv.Perm (Fin capacity)) (position : Fin capacity) :
    poolLabels left ql capacity hl permutation position = poolLabels right qr capacity hr permutation position := by
  subst right
  have heq : (fun key : ↥left => ql key) = (fun key : ↥left => qr key) := by
    funext key
    exact hq key key.property
  unfold poolLabels
  simp only [heq]

theorem labels_congr {left right : Registry} (m bin : ℕ) (ml mr : PieceId → ℝ)
    (hp : pool left m bin = pool right m bin)
    (hq : ∀ key ∈ pool left m bin, quota left m bin ml key = quota right m bin mr key)
    (hl : Good left m bin ml) (hr : Good right m bin mr)
    (permutation : Equiv.Perm (Fin (Bins.binLength (Bins.binStart m bin))))
    (position : Fin (Bins.binLength (Bins.binStart m bin))) :
    labels left m bin ml hl permutation position = labels right m bin mr hr permutation position := by
  exact poolLabels_congr hp _ _ hq _ (capacity_of_good hl) (capacity_of_good hr) permutation position

theorem good_congr {left right : Registry} (m bin : ℕ) (ml mr : PieceId → ℝ)
    (hp : pool left m bin = pool right m bin)
    (hq : ∀ key ∈ pool left m bin, quota left m bin ml key = quota right m bin mr key) :
    Good left m bin ml ↔ Good right m bin mr := by
  have ho : occupancy left m bin ml = occupancy right m bin mr := by
    unfold occupancy
    apply Finset.sum_congr hp
    intro key hkey
    exact hq key (hp.symm ▸ hkey)
  unfold Good
  rw [ho]

end
end TailPacking.BinRevelation

namespace TailPacking.ConstructionRuntime

open Set PackingState Scheduling
noncomputable section
set_option maxHeartbeats 800000

def sampleBinPermutation (m bin : ℕ) (sample : AdaptiveQueries.Sample) :
    Equiv.Perm (Fin (Bins.binLength (Bins.binStart m bin))) :=
  FiniteSampling.samplePermutation _ (unitMark (sample (QueryMachine.businessKey (RuntimeKeys.permutation bin))))

theorem run_after_permutation_labels {m horizon time : ℕ} {sample : AdaptiveQueries.Sample}
    (hphase : (run m horizon time sample).phase = .permutation)
    (hgood : BinRevelation.Good (run m horizon time sample).poolRegistry m
      (run m horizon time sample).currentBin (run m horizon time sample).quotaMarks)
    (position : Fin (Bins.binLength (Bins.binStart m (run m horizon time sample).currentBin))) :
    (run m horizon (time + 1) sample).physical.labels
        (Bins.binStart m (run m horizon time sample).currentBin + position) =
      BinRevelation.labels (run m horizon time sample).poolRegistry m
        (run m horizon time sample).currentBin (run m horizon time sample).quotaMarks hgood
        (sampleBinPermutation m (run m horizon time sample).currentBin sample) position := by
  have hquery : command (run m horizon time sample) =
      some (RuntimeKeys.permutation (run m horizon time sample).currentBin) := by simp [command, hphase]
  have hstep := QueryMachine.machineState_query_step (initial m) command (step m horizon) time sample _ hquery
  change run m horizon (time + 1) sample = step m horizon (run m horizon time sample)
    (some (sample (QueryMachine.businessKey (RuntimeKeys.permutation (run m horizon time sample).currentBin)))) at hstep
  rw [hstep]
  simp only [step, hphase, Option.getD_some, finishPermutation, BinRevelation.evaluate, dif_pos hgood]
  exact LabelLedger.reveal_at_slot _ _ _ _ _

theorem run_good_cached_labels_origin {m : ℕ} (hm : 1 ≤ m) (horizon time : ℕ)
    (sample : AdaptiveQueries.Sample) (bin : ℕ) (hbin : bin ∈ (run m horizon time sample).cached)
    (hgood : (run m horizon time sample).bad bin = none) :
    ∃ previous < time, ∃ _hphase : (run m horizon previous sample).phase = .permutation,
      (run m horizon previous sample).currentBin = bin ∧
      ∃ hg : BinRevelation.Good (run m horizon previous sample).poolRegistry m bin
        (run m horizon previous sample).quotaMarks,
        ∀ position : Fin (Bins.binLength (Bins.binStart m bin)),
          (run m horizon time sample).physical.labels (Bins.binStart m bin + position) =
            BinRevelation.labels (run m horizon previous sample).poolRegistry m bin
              (run m horizon previous sample).quotaMarks hg (sampleBinPermutation m bin sample) position := by
  obtain ⟨previous, hprevious, hphase, hcurrent, hg⟩ :=
    run_good_cached_origin m horizon time sample bin hbin hgood
  subst bin
  refine ⟨previous, hprevious, hphase, rfl, hg, ?_⟩
  intro position
  have hcached := run_after_permutation_cached hphase
  have hi : Bins.binStart m (run m horizon previous sample).currentBin + position ∈
      LabelLedger.indices m (run m horizon previous sample).currentBin := by
    apply Finset.mem_Ico.mpr
    rw [Bins.binStart]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left position.isLt _⟩
  rw [run_labels_eq_on_cached hm horizon sample (Nat.succ_le_of_lt hprevious)
    (LabelLedger.mem_cachedPositions.mpr ⟨_, hcached, hi⟩)]
  exact run_after_permutation_labels hphase hg position

theorem run_good_cached_labels_current {m : ℕ} (hm : 1 ≤ m) (horizon time : ℕ)
    (sample : AdaptiveQueries.Sample) (bin : ℕ) (hlarge : 7 ≤ Bins.binStart m bin)
    (hbin : bin ∈ (run m horizon time sample).cached)
    (hgood : (run m horizon time sample).bad bin = none)
    (hearly : (run m horizon time sample).physical.registry.CreationEarly)
    (hvalid : (run m horizon time sample).physical.registry.AllValid) :
    ∃ hg : BinRevelation.Good (run m horizon time sample).physical.registry m bin (sampleQuotaMark sample),
      ∀ position : Fin (Bins.binLength (Bins.binStart m bin)),
        (run m horizon time sample).physical.labels (Bins.binStart m bin + position) =
          BinRevelation.labels (run m horizon time sample).physical.registry m bin
            (sampleQuotaMark sample) hg (sampleBinPermutation m bin sample) position := by
  obtain ⟨previous, hprevious, hphase, hcurrent, hg, hlabels⟩ :=
    run_good_cached_labels_origin hm horizon time sample bin hbin hgood
  have hwork := run_binWork hm horizon previous sample (Or.inr hphase)
  have hdue : CausalBounds.revealTime (Bins.binStart m bin) ≤
      (run m horizon previous sample).physical.cursor := by simpa only [hcurrent] using hwork.1
  have hpool := run_pool_frozen_after_due hm horizon sample hprevious.le hlarge hdue hearly hvalid
  have hp : BinRevelation.pool (run m horizon previous sample).poolRegistry m bin =
      BinRevelation.pool (run m horizon time sample).physical.registry m bin := by
    rw [hwork.2.1]
    exact hpool.symm
  have hpersist := run_registry_persists m horizon sample hprevious.le
  have hq : ∀ key ∈ BinRevelation.pool (run m horizon previous sample).poolRegistry m bin,
      BinRevelation.quota (run m horizon previous sample).poolRegistry m bin
        (run m horizon previous sample).quotaMarks key =
      BinRevelation.quota (run m horizon time sample).physical.registry m bin (sampleQuotaMark sample) key := by
    intro key hkey
    have hkeyActual : key ∈ BinRevelation.pool (run m horizon previous sample).poolRegistry m
        (run m horizon previous sample).currentBin := by simpa only [hcurrent] using hkey
    have hmark := run_quotaMarks_complete (Or.inl hphase) key hkeyActual
    have hregistered : key ∈ (run m horizon previous sample).physical.registry.registered := by
      simpa only [hwork.2.1] using (Finset.mem_filter.mp hkey).1
    unfold BinRevelation.quota
    rw [hmark, hwork.2.1]
    exact (hpersist.quota_eq m bin key hregistered (sampleQuotaMark sample key)).symm
  have hnow := (BinRevelation.good_congr m bin _ _ hp hq).mp hg
  refine ⟨hnow, ?_⟩
  intro position
  exact (hlabels position).trans (BinRevelation.labels_congr m bin _ _ hp hq hg hnow _ position)

/-- A fixed source registry recovers every real cached label whenever its
per-bin pool agrees with the later pool. Metadata persistence supplies quotas. -/
theorem run_good_cached_labels_frozen {m : ℕ} (hm : 1 ≤ m) (horizon first last : ℕ)
    (sample : AdaptiveQueries.Sample) (horder : first ≤ last) (bin : ℕ)
    (hlarge : 7 ≤ Bins.binStart m bin)
    (hbin : bin ∈ (run m horizon last sample).cached)
    (hgood : (run m horizon last sample).bad bin = none)
    (hearly : (run m horizon last sample).physical.registry.CreationEarly)
    (hvalid : (run m horizon last sample).physical.registry.AllValid)
    (hpool : BinRevelation.pool (run m horizon last sample).physical.registry m bin =
      BinRevelation.pool (run m horizon first sample).physical.registry m bin) :
    ∃ hg : BinRevelation.Good (run m horizon first sample).physical.registry m bin (sampleQuotaMark sample),
      ∀ position : Fin (Bins.binLength (Bins.binStart m bin)),
        (run m horizon last sample).physical.labels (Bins.binStart m bin + position) =
          BinRevelation.labels (run m horizon first sample).physical.registry m bin
            (sampleQuotaMark sample) hg (sampleBinPermutation m bin sample) position := by
  obtain ⟨hnow, hlabels⟩ := run_good_cached_labels_current hm horizon last sample bin hlarge hbin hgood hearly hvalid
  have hpersist := run_registry_persists m horizon sample horder
  have hq : ∀ key ∈ BinRevelation.pool (run m horizon last sample).physical.registry m bin,
      BinRevelation.quota (run m horizon last sample).physical.registry m bin (sampleQuotaMark sample) key =
        BinRevelation.quota (run m horizon first sample).physical.registry m bin (sampleQuotaMark sample) key := by
    intro key hkey
    have hf : key ∈ BinRevelation.pool (run m horizon first sample).physical.registry m bin := hpool ▸ hkey
    exact hpersist.quota_eq m bin key (Finset.mem_filter.mp hf).1 (sampleQuotaMark sample key)
  have hfrozen := (BinRevelation.good_congr m bin _ _ hpool hq).mp hnow
  refine ⟨hfrozen, ?_⟩
  intro position
  exact (hlabels position).trans (BinRevelation.labels_congr m bin _ _ hpool hq hnow hfrozen _ position)

theorem eventually_run_good_cached_labels_frozen (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀, ∀ horizon first last : ℕ, ∀ sample : AdaptiveQueries.Sample,
      first ≤ last → ∀ bin : ℕ,
      bin ∈ (run m horizon last sample).cached → (run m horizon last sample).bad bin = none →
      BinRevelation.pool (run m horizon last sample).physical.registry m bin =
        BinRevelation.pool (run m horizon first sample).physical.registry m bin →
      ∃ hg : BinRevelation.Good (run m horizon first sample).physical.registry m bin (sampleQuotaMark sample),
        ∀ position : Fin (Bins.binLength (Bins.binStart m bin)),
          (run m horizon last sample).physical.labels (Bins.binStart m bin + position) =
            BinRevelation.labels (run m horizon first sample).physical.registry m bin
              (sampleQuotaMark sample) hg (sampleBinPermutation m bin sample) position := by
  obtain ⟨b, hb, hinvariant⟩ := RuntimeGeometry.eventually_run_invariant a ha haUpper
  refine ⟨max b 7, hb.trans (le_max_left _ _), ?_⟩
  intro m hm horizon first last sample horder bin hbin hgood hpool
  have hbm := (le_max_left b 7).trans hm
  have hm1 := hb.trans hbm
  have hlarge : 7 ≤ Bins.binStart m bin := by
    have := Bins.binStart_lower m hm1 bin
    omega
  obtain ⟨invariant⟩ := hinvariant m hbm horizon last sample
  exact run_good_cached_labels_frozen hm1 horizon first last sample horder bin hlarge hbin hgood
    invariant.frame.creation_early invariant.certificate.core.valid_records hpool

end
end TailPacking.ConstructionRuntime
