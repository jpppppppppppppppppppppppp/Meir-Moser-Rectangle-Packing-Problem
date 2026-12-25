import ProofFormalization.AllocationCertificates

/-! Actual-run preservation of literal assignments, inherited-label origins,
and protection of completed windows by cached whole-bin certificates. -/

namespace TailPacking.ConstructionRuntime

open Set PackingState Scheduling

noncomputable section

structure Records (m : ℕ) (state : State) : Prop where
  covered : state.physical.registry.CoveredAssignments m state.cached
  canonical : state.physical.registry.CanonicalAssignments state.physical.labels m
  sources : state.physical.registry.LabelSources state.physical.labels m
  jobs : state.physical.registry.JobsOnly

theorem initial_records (m : ℕ) : Records m (initial m) :=
  ⟨Registry.empty_coveredAssignments m ∅, Registry.empty_canonicalAssignments m,
    Registry.empty_labelSources m, Registry.empty_jobsOnly m⟩

theorem Records.transfer {m : ℕ} {before after : State} (h : Records m before)
    (hregistry : after.physical.registry = before.physical.registry)
    (hlabels : after.physical.labels = before.physical.labels) (hcached : before.cached ⊆ after.cached) :
    Records m after := by
  constructor
  · rw [hregistry]
    exact Registry.coveredAssignments_mono h.covered hcached
  · rw [hregistry, hlabels]
    exact h.canonical
  · rw [hregistry, hlabels]
    exact h.sources
  · rw [hregistry]
    exact h.jobs

theorem Records.cacheBad {m : ℕ} {state : State} (h : Records m state) (reason : Failure) :
    Records m (cacheBad state reason) :=
  h.transfer rfl rfl (Finset.subset_insert _ _)

theorem checkAllocation_records {m : ℕ} (hm : 1 ≤ m) {state : State} (h : Records m state)
    (key : PieceId) : Records m (checkAllocation m state key) := by
  unfold checkAllocation
  dsimp only
  split
  · exact h.transfer rfl rfl (Finset.Subset.refl _)
  · split
    · exact h.transfer rfl rfl (Finset.Subset.refl _)
    · rename_i hrequired
      split
      · exact ⟨Registry.assign_coveredAssignments h.covered key _
            (requiredBinFailure_covers_retained m hm state _ hrequired),
          Registry.assign_canonicalAssignments h.canonical key,
          Registry.labelSources_of_persists h.sources (Registry.assign_persists _ _ _), h.jobs⟩
      · exact h.transfer rfl rfl (Finset.Subset.refl _)

theorem finishPermutation_records {m : ℕ} (hm : 1 ≤ m) {state : State} (h : Records m state)
    (hwork : BinWork m state) (huncached : UncachedBin state) (hphase : state.phase = .permutation)
    (mark : ℝ) : Records m (finishPermutation m state mark) := by
  classical
  have hregistry := (hwork (Or.inr hphase)).2.1
  have hfresh := huncached (Or.inr hphase)
  by_cases hgood : BinRevelation.Good state.poolRegistry m state.currentBin state.quotaMarks
  · simp only [finishPermutation, BinRevelation.evaluate, dif_pos hgood]
    refine ⟨Registry.coveredAssignments_mono h.covered (Finset.subset_insert _ _), ?_, ?_, h.jobs⟩
    · exact Registry.reveal_canonicalAssignments hm h.canonical h.covered state.currentBin hfresh _
    · change state.physical.registry.LabelSources
        (LabelLedger.reveal state.physical.labels m state.currentBin
          (BinRevelation.labels state.poolRegistry m state.currentBin state.quotaMarks hgood
            (FiniteSampling.samplePermutation _ (unitMark mark)))) m
      have hsourcePool : state.poolRegistry.LabelSources state.physical.labels m := by
        rw [hregistry]
        exact h.sources
      have hp : Registry.Persists state.poolRegistry state.physical.registry := by
        rw [hregistry]
        exact Registry.Persists.refl _
      exact Registry.labelSources_of_persists
        (BinRevelation.reveal_labelSources hm hsourcePool _ _ hgood _) hp
  · simp only [finishPermutation, BinRevelation.evaluate, dif_neg hgood]
    exact h.cacheBad _

theorem finishSplit_records {m : ℕ} {state : State} (h : Records m state) (mark : ℝ) :
    Records m (finishSplit state mark) := by
  cases hrow : state.row with
  | none =>
    simp only [finishSplit, hrow, fail]
    exact h.transfer rfl rfl (Finset.Subset.refl _)
  | some row =>
    cases hparent : state.parent with
    | some key =>
      simp only [finishSplit, hrow, hparent, Physical.State.commitInherited]
      refine ⟨Registry.registerGeometry_coveredAssignments (Registry.activate_coveredAssignments h.covered key) _ _,
        Registry.registerGeometry_canonicalAssignments (Registry.activate_canonicalAssignments h.canonical key) _ _,
        ?_, Registry.registerGeometry_jobsOnly h.jobs _ state.physical.cursor⟩
      exact Registry.labelSources_of_persists h.sources
        ((Registry.activate_persists _ _).trans (Registry.registerGeometry_persists _ _ _))
    | none =>
      by_cases hfit : row.H ≤ (state.physical.geometry.rectangles .primary).longSide
      · simp only [finishSplit, hrow, hparent, dif_pos hfit, Physical.State.commitMain]
        exact ⟨Registry.registerGeometry_coveredAssignments h.covered _ _,
          Registry.registerGeometry_canonicalAssignments h.canonical _ _,
          Registry.labelSources_of_persists h.sources (Registry.registerGeometry_persists _ _ _),
          Registry.registerGeometry_jobsOnly h.jobs _ state.physical.cursor⟩
      · simp only [finishSplit, hrow, hparent, dif_neg hfit, fail]
        exact h.transfer rfl rfl (Finset.Subset.refl _)

theorem step_records {m : ℕ} (hm : 1 ≤ m) (horizon : ℕ) (state : State) (reply : QueryMachine.Reply)
    (h : Records m state) (hwork : BinWork m state) (huncached : UncachedBin state) :
    Records m (step m horizon state reply) := by
  classical
  cases hphase : state.phase <;> simp only [step, hphase]
  case permutation => exact finishPermutation_records hm h hwork huncached hphase _
  case split => exact finishSplit_records h _
  case allocations =>
    cases hqueue : state.allocationQueue with
    | nil => exact h.transfer rfl rfl (Finset.Subset.refl _)
    | cons key rest =>
      simpa only [hphase] using checkAllocation_records hm (state := { state with allocationQueue := rest })
        (h.transfer rfl rfl (Finset.Subset.refl _)) key
  all_goals try simp only [finishQuotas, cacheBad, checkLoads, chooseMain, chooseInherited, selectRow,
    finishHeight, prepareSplit, prepareQuota, fail]
  all_goals repeat' split
  all_goals first | exact h.transfer rfl rfl (Finset.Subset.refl _) | exact h.transfer rfl rfl (Finset.subset_insert _ _)

theorem run_records {m : ℕ} (hm : 1 ≤ m) (horizon time : ℕ) (sample : AdaptiveQueries.Sample) :
    Records m (run m horizon time sample) := by
  induction time with
  | zero => exact initial_records m
  | succ time ih =>
    unfold run
    rw [QueryMachine.machineState_succ]
    exact step_records hm horizon _ _ ih (run_binWork hm horizon time sample)
      (run_uncachedBin m horizon time sample)

theorem run_assignments_respect_labels {m : ℕ} (hm : 1 ≤ m) (horizon time : ℕ)
    (sample : AdaptiveQueries.Sample) :
    (run m horizon time sample).physical.registry.RespectsLabels (run m horizon time sample).physical.labels :=
  Registry.canonicalAssignments_respectsLabels (run_records hm horizon time sample).canonical

end

end TailPacking.ConstructionRuntime
