import ProofFormalization.RegistryPersistence

/-! What the runtime's certificate tests establish about actual allocations. -/

namespace TailPacking.ConstructionRuntime

open Set PackingState Scheduling

noncomputable section

theorem requiredBinFailure_none_iff (state : State) (bins : Finset ℕ) :
    requiredBinFailure state bins = none ↔ ∀ b ∈ bins, b ∈ state.cached ∧ state.bad b = none := by
  classical
  unfold requiredBinFailure
  dsimp only
  split
  · rename_i hnonempty
    constructor
    · intro hfalse
      cases hfalse
    · intro hall
      obtain ⟨b, hb⟩ := hnonempty
      have hb' := Finset.mem_filter.mp hb
      have hg := hall b hb'.1
      rcases hb'.2 with hnot | hbad
      · exact False.elim (hnot hg.1)
      · simp [hg.2] at hbad
  · rename_i hempty
    simp only [true_iff]
    intro b hb
    have hnot : ¬ (b ∉ state.cached ∨ (state.bad b).isSome) := by
      intro hbad
      exact hempty ⟨b, Finset.mem_filter.mpr ⟨hb, hbad⟩⟩
    refine ⟨by tauto, ?_⟩
    cases hbad : state.bad b with
    | none => rfl
    | some reason => exact False.elim (hnot (Or.inr (by simp [hbad])))

theorem requiredBinFailure_covers_retained (m : ℕ) (hm : 1 ≤ m) (state : State) (job : JobRecord)
    (h : requiredBinFailure state (Bins.completeBins m job.height) = none) :
    Bins.retainedWindow m job.height ⊆ LabelLedger.cachedPositions m state.cached := by
  apply LabelLedger.retainedWindow_cached hm
  intro b hb
  exact ((requiredBinFailure_none_iff state _).mp h b hb).1

end

end TailPacking.ConstructionRuntime

namespace TailPacking.Scheduling.Registry

open Set PackingState

noncomputable section

def CoveredAssignments (registry : Registry) (m : ℕ) (cached : Finset ℕ) : Prop :=
  ∀ key ∈ registry.registered, ∀ assigned : Finset ℕ,
    (registry.records key).assignment = some assigned →
    Bins.retainedWindow m (registry.records key).height ⊆ LabelLedger.cachedPositions m cached

theorem empty_coveredAssignments (m : ℕ) (cached : Finset ℕ) : (empty m).CoveredAssignments m cached := by
  intro key hkey
  simp [empty] at hkey

theorem coveredAssignments_mono {registry : Registry} {m : ℕ} {cached more : Finset ℕ}
    (h : registry.CoveredAssignments m cached) (hmore : cached ⊆ more) :
    registry.CoveredAssignments m more := by
  intro key hkey assigned hassigned
  exact (h key hkey assigned hassigned).trans (LabelLedger.cachedPositions_mono hmore)

theorem assign_coveredAssignments {registry : Registry} {m : ℕ} {cached : Finset ℕ}
    (h : registry.CoveredAssignments m cached) (key : PieceId) (assigned : Finset ℕ)
    (hcovered : Bins.retainedWindow m (registry.records key).height ⊆ LabelLedger.cachedPositions m cached) :
    (registry.assign key assigned).CoveredAssignments m cached := by
  intro other hother members hmembers
  by_cases heq : other = key
  · subst other
    rw [assign_record]
    exact hcovered
  · rw [assign_other_record registry key assigned heq] at hmembers ⊢
    exact h other hother members hmembers

theorem activate_coveredAssignments {registry : Registry} {m : ℕ} {cached : Finset ℕ}
    (h : registry.CoveredAssignments m cached) (key : PieceId) :
    (registry.activate key).CoveredAssignments m cached := by
  intro other hother assigned hassigned
  rw [activate_assignment] at hassigned
  rw [((activate_persists registry key).2 other hother).2.1]
  exact h other hother assigned hassigned

theorem registerGeometry_coveredAssignments {registry : Registry} {m : ℕ} {cached : Finset ℕ}
    (h : registry.CoveredAssignments m cached) (after : State) (created : ℕ) :
    (registry.registerGeometry after created).CoveredAssignments m cached := by
  intro key hkey assigned hassigned
  by_cases hnew : key ∈ registry.newGeometryKeys after
  · change ((registry.extend _ _).records key).assignment = some assigned at hassigned
    rw [extend_new_record registry _ _ hnew] at hassigned
    cases hassigned
  · have hold := (Finset.mem_union.mp hkey).resolve_right hnew
    rw [registerGeometry_old_record registry after created key hold] at hassigned ⊢
    exact h key hold assigned hassigned

theorem canonicalAssignments_respectsLabels {registry : Registry} {label : ℕ → IndexLabel} {m : ℕ}
    (h : registry.CanonicalAssignments label m) : registry.RespectsLabels label := by
  intro key hkey assigned hassigned i hi
  rw [h key hkey assigned hassigned] at hi
  exact (Finset.mem_filter.mp hi).2

theorem assign_canonicalAssignments {registry : Registry} {label : ℕ → IndexLabel} {m : ℕ}
    (h : registry.CanonicalAssignments label m) (key : PieceId) :
    (registry.assign key (ActualJobAllocation.assignment label m (registry.records key) key)).CanonicalAssignments label m := by
  intro other hother assigned hassigned
  by_cases heq : other = key
  · subst other
    rw [assign_record] at hassigned ⊢
    have heq := Option.some.inj hassigned
    exact heq.symm
  · rw [assign_other_record registry key _ heq] at hassigned ⊢
    exact h other hother assigned hassigned

theorem activate_canonicalAssignments {registry : Registry} {label : ℕ → IndexLabel} {m : ℕ}
    (h : registry.CanonicalAssignments label m) (key : PieceId) :
    (registry.activate key).CanonicalAssignments label m := by
  intro other hother assigned hassigned
  rw [activate_assignment] at hassigned
  rw [h other hother assigned hassigned]
  unfold ActualJobAllocation.assignment
  rw [((activate_persists registry key).2 other hother).2.1]

theorem registerGeometry_canonicalAssignments {registry : Registry} {label : ℕ → IndexLabel} {m : ℕ}
    (h : registry.CanonicalAssignments label m) (after : State) (created : ℕ) :
    (registry.registerGeometry after created).CanonicalAssignments label m := by
  intro key hkey assigned hassigned
  by_cases hnew : key ∈ registry.newGeometryKeys after
  · change ((registry.extend _ _).records key).assignment = some assigned at hassigned
    rw [extend_new_record registry _ _ hnew] at hassigned
    cases hassigned
  · have hold := (Finset.mem_union.mp hkey).resolve_right hnew
    rw [registerGeometry_old_record registry after created key hold] at hassigned ⊢
    exact h key hold assigned hassigned

theorem reveal_canonicalAssignments {registry : Registry} {old : ℕ → IndexLabel} {m : ℕ} (hm : 1 ≤ m)
    (h : registry.CanonicalAssignments old m) {cached : Finset ℕ} (hc : registry.CoveredAssignments m cached)
    (bin : ℕ) (hbin : bin ∉ cached)
    (labels : Fin (Bins.binLength (Bins.binStart m bin)) → IndexLabel) :
    registry.CanonicalAssignments (LabelLedger.reveal old m bin labels) m := by
  apply canonicalAssignments_relabel h
  intro key hkey assigned hassigned i hi
  exact LabelLedger.reveal_eq_on_cached hm old cached bin hbin labels (hc key hkey assigned hassigned hi)

theorem labelSources_of_persists {before after : Registry} {label : ℕ → IndexLabel} {m : ℕ}
    (h : before.LabelSources label m) (hp : before.Persists after) : after.LabelSources label m := by
  intro i key hlabel
  have hs := h i key hlabel
  refine ⟨hp.1 hs.1, ?_⟩
  rw [(hp.2 key hs.1).2.1]
  exact hs.2

end

end TailPacking.Scheduling.Registry
