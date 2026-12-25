import ProofFormalization.MainFrontier
import ProofFormalization.AssignmentCommit
import ProofFormalization.RevealSchedule

/-!
# Cached label stability for the actual physical state

Whole-bin revelation only changes the selected bin. Completed allocations
protect their entire retained windows, rather than just their chosen members;
therefore the literal allocation filters remain valid after later revelations.
-/

namespace TailPacking.LabelLedger

open Set Scheduling PackingState

noncomputable section

def cachedPositions (m : ℕ) (cached : Finset ℕ) : Finset ℕ :=
  cached.biUnion (indices m)

theorem mem_cachedPositions {m i : ℕ} {cached : Finset ℕ} :
    i ∈ cachedPositions m cached ↔ ∃ b ∈ cached, i ∈ indices m b := by
  exact Finset.mem_biUnion

theorem cachedPositions_mono {m : ℕ} {cached more : Finset ℕ} (h : cached ⊆ more) :
    cachedPositions m cached ⊆ cachedPositions m more := by
  intro i hi
  obtain ⟨b, hb, hi⟩ := mem_cachedPositions.mp hi
  exact mem_cachedPositions.mpr ⟨b, h hb, hi⟩

theorem reveal_eq_on_cached {m : ℕ} (hm : 1 ≤ m) (old : ℕ → IndexLabel)
    (cached : Finset ℕ) (b : ℕ) (hb : b ∉ cached)
    (labels : Fin (Bins.binLength (Bins.binStart m b)) → IndexLabel)
    {i : ℕ} (hi : i ∈ cachedPositions m cached) : reveal old m b labels i = old i := by
  obtain ⟨c, hc, hi⟩ := mem_cachedPositions.mp hi
  apply reveal_outside
  have hne : c ≠ b := by intro heq; subst c; exact hb hc
  exact Finset.disjoint_left.mp (indices_disjoint m hm hne) hi

theorem retainedWindow_cached {m : ℕ} (hm : 1 ≤ m) {H : ℝ}
    {cached : Finset ℕ} (hbins : Bins.completeBins m H ⊆ cached) :
    Bins.retainedWindow m H ⊆ cachedPositions m cached := by
  rw [← Bins.completeBins_biUnion_eq_retainedWindow m hm H]
  intro i hi
  obtain ⟨b, hb, hi⟩ := Finset.mem_biUnion.mp hi
  exact mem_cachedPositions.mpr ⟨b, hbins hb, hi⟩

end

end TailPacking.LabelLedger

namespace TailPacking.Scheduling.Registry

open Set PackingState

noncomputable section

def CanonicalAssignments (registry : Registry) (label : ℕ → IndexLabel) (m : ℕ) : Prop :=
  ∀ key ∈ registry.registered, ∀ assigned : Finset ℕ,
    (registry.records key).assignment = some assigned →
    assigned = ActualJobAllocation.assignment label m (registry.records key) key

theorem canonicalAssignments_relabel {registry : Registry} {old new : ℕ → IndexLabel} {m : ℕ}
    (h : registry.CanonicalAssignments old m)
    (hagree : ∀ key ∈ registry.registered, ∀ assigned : Finset ℕ,
      (registry.records key).assignment = some assigned →
      ∀ i ∈ Bins.retainedWindow m (registry.records key).height, new i = old i) :
    registry.CanonicalAssignments new m := by
  intro key hkey assigned hassigned
  rw [h key hkey assigned hassigned]
  unfold ActualJobAllocation.assignment
  apply Finset.filter_congr
  intro i hi
  rw [hagree key hkey assigned hassigned i hi]

end

end TailPacking.Scheduling.Registry

namespace TailPacking.Physical.State

open Set PackingState Scheduling

noncomputable section

def commitLabels (state : Physical.State) (labels : ℕ → IndexLabel) : Physical.State :=
  { state with labels := labels }

theorem commitLabels_core {m : ℕ} {state : Physical.State} (h : state.Core m)
    (labels : ℕ → IndexLabel)
    (hassigned : ∀ key ∈ state.registry.registered, ∀ assigned : Finset ℕ,
      (state.registry.records key).assignment = some assigned →
      ∀ i ∈ assigned, labels i = state.labels i)
    (hmain : ∀ i ∈ state.mainReserved, labels i = state.labels i) :
    (state.commitLabels labels).Core m := by
  refine ⟨h.cursor_lower, h.partition, h.placed_prefix, h.no_earlier, h.source_tracked, h.job_geometry,
    h.registered_sources, h.jobs_only, h.valid_records, h.waiting, h.pending, ?_, ?_,
    h.materialized_sources, h.materialized_complete⟩
  · intro key hkey assigned hassignment i hi
    exact (hassigned key hkey assigned hassignment i hi).trans
      (h.labels_respected key hkey assigned hassignment i hi)
  · intro i hi
    exact (hmain i hi).trans (h.main_labels i hi)

theorem commitLabels_mainFrontier {m : ℕ} {state : Physical.State} (h : state.MainFrontier m)
    (labels : ℕ → IndexLabel)
    (hnext : labels state.nextMain = state.labels state.nextMain)
    (hearlier : ∀ i : ℕ, m ≤ i → i < state.nextMain → labels i = state.labels i) :
    (state.commitLabels labels).MainFrontier m := by
  refine ⟨h.cursor_le_next, hnext.trans h.next_label, h.reserved_before, ?_⟩
  intro i hi hlt hmain
  exact h.earlier_main_reserved i hi hlt ((hearlier i hi hlt).symm.trans hmain)

/-- Protected uses of labels always lie in bins whose certificates have
already been cached. This invariant refers to actual finite sets. -/
structure CachedUses (m : ℕ) (state : Physical.State) (cached : Finset ℕ) : Prop where
  assignments : ∀ key ∈ state.registry.registered, ∀ assigned : Finset ℕ,
    (state.registry.records key).assignment = some assigned → assigned ⊆ LabelLedger.cachedPositions m cached
  main : state.mainReserved ⊆ LabelLedger.cachedPositions m cached
  frontier : ∀ i : ℕ, m ≤ i → i ≤ state.nextMain → i ∈ LabelLedger.cachedPositions m cached

theorem reveal_core {m : ℕ} (hm : 1 ≤ m) {state : Physical.State}
    (h : state.Core m) {cached : Finset ℕ} (hc : state.CachedUses m cached)
    (b : ℕ) (hb : b ∉ cached)
    (labels : Fin (Bins.binLength (Bins.binStart m b)) → IndexLabel) :
    (state.commitLabels (LabelLedger.reveal state.labels m b labels)).Core m := by
  apply commitLabels_core h
  · intro key hkey assigned hassigned i hi
    exact LabelLedger.reveal_eq_on_cached hm state.labels cached b hb labels
      (hc.assignments key hkey assigned hassigned hi)
  · intro i hi
    exact LabelLedger.reveal_eq_on_cached hm state.labels cached b hb labels (hc.main hi)

theorem reveal_mainFrontier {m : ℕ} (hm : 1 ≤ m) {state : Physical.State}
    (hcore : state.Core m) (h : state.MainFrontier m) {cached : Finset ℕ}
    (hc : state.CachedUses m cached) (b : ℕ) (hb : b ∉ cached)
    (labels : Fin (Bins.binLength (Bins.binStart m b)) → IndexLabel) :
    (state.commitLabels (LabelLedger.reveal state.labels m b labels)).MainFrontier m := by
  apply commitLabels_mainFrontier h
  · exact LabelLedger.reveal_eq_on_cached hm state.labels cached b hb labels
      (hc.frontier state.nextMain (hcore.cursor_lower.trans h.cursor_le_next) le_rfl)
  · intro i hi hlt
    exact LabelLedger.reveal_eq_on_cached hm state.labels cached b hb labels (hc.frontier i hi hlt.le)

theorem reveal_cachedUses {m : ℕ} {state : Physical.State} {cached : Finset ℕ}
    (hc : state.CachedUses m cached) (b : ℕ) (labels : ℕ → IndexLabel) :
    (state.commitLabels labels).CachedUses m (insert b cached) := by
  have hmono := LabelLedger.cachedPositions_mono (m := m) (Finset.subset_insert b cached)
  exact ⟨fun key hkey assigned hassigned => (hc.assignments key hkey assigned hassigned).trans hmono,
    hc.main.trans hmono, fun i hi hle => hmono (hc.frontier i hi hle)⟩

end

end TailPacking.Physical.State
