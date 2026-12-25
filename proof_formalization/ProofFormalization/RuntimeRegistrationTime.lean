import ProofFormalization.RuntimeCreation

/-! Actual birth timestamps prevent late additions to already due bin pools. -/

namespace TailPacking.Scheduling.Registry

open PackingState

noncomputable section

theorem registerGeometry_new_created (registry : Registry) (geometry : State) (created : ℕ)
    (key : PieceId) (hnew : key ∈ (registry.registerGeometry geometry created).registered)
    (hold : key ∉ registry.registered) :
    ((registry.registerGeometry geometry created).records key).created = created := by
  have hkey : key ∈ registry.newGeometryKeys geometry := (Finset.mem_union.mp hnew).resolve_left hold
  change ((registry.extend _ _).records key).created = _
  rw [extend_new_record registry _ _ hkey]
  rfl

end

end TailPacking.Scheduling.Registry

namespace TailPacking.ConstructionRuntime

open PackingState Scheduling

noncomputable section

theorem finishSplit_new_registered_created (runtime : State) (mark : ℝ) (key : PieceId)
    (hnew : key ∈ (finishSplit runtime mark).physical.registry.registered)
    (hold : key ∉ runtime.physical.registry.registered) :
    ((finishSplit runtime mark).physical.registry.records key).created = runtime.physical.cursor := by
  cases hrow : runtime.row with
  | none =>
    simp only [finishSplit, hrow, fail] at hnew
    exact (hold hnew).elim
  | some row =>
    cases hparent : runtime.parent with
    | some parent =>
      simp only [finishSplit, hrow, hparent, Physical.State.commitInherited] at hnew ⊢
      exact Registry.registerGeometry_new_created _ _ _ key hnew hold
    | none =>
      by_cases hfit : row.H ≤ (runtime.physical.geometry.rectangles .primary).longSide
      · simp only [finishSplit, hrow, hparent, dif_pos hfit, Physical.State.commitMain] at hnew ⊢
        exact Registry.registerGeometry_new_created _ _ _ key hnew hold
      · simp only [finishSplit, hrow, hparent, dif_neg hfit, fail] at hnew
        exact (hold hnew).elim

theorem step_new_registered_created (m horizon : ℕ) (runtime : State) (reply : QueryMachine.Reply)
    (key : PieceId) (hnew : key ∈ (step m horizon runtime reply).physical.registry.registered)
    (hold : key ∉ runtime.physical.registry.registered) :
    ((step m horizon runtime reply).physical.registry.records key).created = runtime.physical.cursor := by
  revert hnew
  cases hphase : runtime.phase <;> simp only [step, hphase]
  case split => exact fun hnew => finishSplit_new_registered_created runtime _ key hnew hold
  all_goals try simp only [finishQuotas, cacheBad, finishPermutation, checkLoads, checkAllocation,
    chooseMain, chooseInherited, selectRow, finishHeight, prepareSplit, prepareQuota, fail]
  all_goals repeat' ((try dsimp only); split)
  all_goals exact fun hnew => (hold hnew).elim

/-- If a job was not yet registered at an earlier query step, its stored birth
timestamp is at least that step's physical cursor. -/
theorem run_late_registered_created (m horizon : ℕ) (sample : AdaptiveQueries.Sample)
    {first last : ℕ} (horder : first ≤ last) (key : PieceId)
    (hkey : key ∈ (run m horizon last sample).physical.registry.registered)
    (hnot : key ∉ (run m horizon first sample).physical.registry.registered) :
    (run m horizon first sample).physical.cursor ≤
      ((run m horizon last sample).physical.registry.records key).created := by
  induction last, horder using Nat.le_induction with
  | base => exact (hnot hkey).elim
  | @succ last horder ih =>
    by_cases hold : key ∈ (run m horizon last sample).physical.registry.registered
    · have heq := (run_registry_persists m horizon sample (Nat.le_succ last)).2 key hold
      rw [heq.2.2]
      exact ih hold
    · have hbirth : ((run m horizon (last + 1) sample).physical.registry.records key).created =
          (run m horizon last sample).physical.cursor := by
        unfold run at hkey ⊢
        rw [QueryMachine.machineState_succ] at hkey ⊢
        exact step_new_registered_created m horizon _ _ key hkey hold
      rw [hbirth]
      exact run_cursor_mono m horizon sample horder

theorem run_registered_of_created_lt_cursor (m horizon : ℕ) (sample : AdaptiveQueries.Sample)
    {first last : ℕ} (horder : first ≤ last) (key : PieceId)
    (hkey : key ∈ (run m horizon last sample).physical.registry.registered)
    (hcreated : ((run m horizon last sample).physical.registry.records key).created <
      (run m horizon first sample).physical.cursor) :
    key ∈ (run m horizon first sample).physical.registry.registered := by
  by_contra hnot
  exact (not_lt_of_ge (run_late_registered_created m horizon sample horder key hkey hnot)) hcreated

theorem early_creation_lt_due_cursor {m bin cursor : ℕ} (hm : 1 ≤ m)
    (hlarge : 7 ≤ Bins.binStart m bin)
    (hdue : CausalBounds.revealTime (Bins.binStart m bin) ≤ cursor)
    {registry : Registry} (hearly : registry.CreationEarly) (hvalid : registry.AllValid) (key : PieceId)
    (hkey : key ∈ BinRevelation.pool registry m bin) : (registry.records key).created < cursor := by
  have hpool := Finset.mem_filter.mp hkey
  have hj := hvalid key hpool.1
  have hadmissible := Bins.complete_bin_start_in_window m hm _ hj.2.2.2.1
    (Windows.admissible_finite hj.1) bin hpool.2
  have hcreated := hearly key hpool.1 _ hadmissible
  have hfloor : (9 / 10 : ℝ) * Bins.binStart m bin <
      (CausalBounds.revealTime (Bins.binStart m bin) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hreal : (7 : ℝ) ≤ Bins.binStart m bin := by exact_mod_cast hlarge
  have hdueReal : (CausalBounds.revealTime (Bins.binStart m bin) : ℝ) ≤ cursor := by exact_mod_cast hdue
  have hlt : ((registry.records key).created : ℝ) < cursor := by linarith
  exact_mod_cast hlt

/-- Once a bin was due, every later job contributing to it was already
registered. The proof uses actual timestamps and the early-creation invariant. -/
theorem run_pool_frozen_after_due {m : ℕ} (hm : 1 ≤ m) (horizon : ℕ)
    (sample : AdaptiveQueries.Sample) {first last bin : ℕ} (horder : first ≤ last)
    (hlarge : 7 ≤ Bins.binStart m bin)
    (hdue : CausalBounds.revealTime (Bins.binStart m bin) ≤ (run m horizon first sample).physical.cursor)
    (hearly : (run m horizon last sample).physical.registry.CreationEarly)
    (hvalid : (run m horizon last sample).physical.registry.AllValid) :
    BinRevelation.pool (run m horizon last sample).physical.registry m bin =
      BinRevelation.pool (run m horizon first sample).physical.registry m bin := by
  classical
  have hpersist := run_registry_persists m horizon sample horder
  ext key
  constructor
  · intro hkey
    have hcreated := early_creation_lt_due_cursor hm hlarge hdue hearly hvalid key hkey
    have hregistered := run_registered_of_created_lt_cursor m horizon sample horder key
      (Finset.mem_filter.mp hkey).1 hcreated
    have hheight := (hpersist.2 key hregistered).2.1
    exact Finset.mem_filter.mpr ⟨hregistered, by simpa only [hheight] using (Finset.mem_filter.mp hkey).2⟩
  · intro hkey
    have hold := Finset.mem_filter.mp hkey
    have hheight := (hpersist.2 key hold.1).2.1
    exact Finset.mem_filter.mpr ⟨hpersist.1 hold.1, by simpa only [hheight] using hold.2⟩

end

end TailPacking.ConstructionRuntime
