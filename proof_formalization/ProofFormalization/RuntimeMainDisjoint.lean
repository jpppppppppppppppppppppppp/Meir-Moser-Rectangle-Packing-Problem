import ProofFormalization.RuntimeInvariant
import ProofFormalization.RuntimeMainData

/-! Actual height-query groups are committed before a later height query,
and different groups have disjoint index sets. -/

namespace TailPacking.ConstructionRuntime

open PackingState Scheduling RuntimeGeometry

noncomputable section

theorem step_mainReserved_mono (m horizon : ℕ) (runtime : State) (reply : QueryMachine.Reply) :
    runtime.physical.mainReserved ⊆ (step m horizon runtime reply).physical.mainReserved := by
  cases hphase : runtime.phase <;> simp only [step, hphase]
  case split =>
    cases hrow : runtime.row with
    | none => simp only [finishSplit, hrow, fail]; exact Finset.Subset.refl _
    | some row =>
      cases hparent : runtime.parent with
      | some parent =>
        simp only [finishSplit, hrow, hparent]
        exact Finset.Subset.refl _
      | none =>
        by_cases hfit : row.H ≤ (runtime.physical.geometry.rectangles .primary).longSide
        · simp only [finishSplit, hrow, hparent, dif_pos hfit]
          exact Finset.subset_union_left
        · simp only [finishSplit, hrow, hparent, dif_neg hfit, fail]
          exact Finset.Subset.refl _
  all_goals try simp only [finishQuotas, finishPermutation, cacheBad, checkLoads, checkAllocation, chooseMain,
    chooseInherited, selectRow, finishHeight, prepareSplit, prepareQuota, fail]
  all_goals repeat' split
  all_goals exact Finset.Subset.refl _

theorem run_mainReserved_mono (m horizon : ℕ) (sample : AdaptiveQueries.Sample) :
    Monotone (fun time => (run m horizon time sample).physical.mainReserved) := by
  apply monotone_nat_of_le_succ
  intro time
  unfold run
  rw [QueryMachine.machineState_succ]
  exact step_mainReserved_mono _ _ _ _

theorem run_succ_step (m horizon time : ℕ) (sample : AdaptiveQueries.Sample) :
    ∃ reply, run m horizon (time + 1) sample = step m horizon (run m horizon time sample) reply := by
  unfold run
  rw [QueryMachine.machineState_succ]
  exact ⟨_, rfl⟩

theorem finishHeight_selected_parent (runtime : State) (mark : ℝ) :
    (finishHeight runtime mark).selected = runtime.selected ∧
      (finishHeight runtime mark).parent = runtime.parent := by
  unfold finishHeight
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

theorem rowReady_finish_mainReserved {m : ℕ} {a : ℝ} {runtime : State} {row : RowOperation.PrescribedRow}
    (ready : RowReady m a runtime row) (hrow : runtime.row = some row)
    (hparent : runtime.parent = none) (mark : ℝ) :
    (finishSplit runtime mark).physical.mainReserved = runtime.physical.mainReserved ∪ rowMembers row := by
  cases ready with
  | inherited key hp _ _ _ _ _ => rw [hparent] at hp; cases hp
  | main _ _ batch U hl hu hf _ he _ =>
    rw [finishSplit_main runtime row hrow hparent (he.height.trans_le hf) mark]
    rfl

/-- This is the actual three-command sequence following a height query;
there is no assumption that its intermediate checks succeed. -/
theorem eventually_height_group_committed (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ horizon time sample,
      (run m horizon time sample).phase = .height →
      (run m horizon (time + 1) sample).phase = .prepareSplit ∧
      (run m horizon (time + 2) sample).phase = .split ∧
      (run m horizon (time + 3) sample).phase = .advance ∧
      (run m horizon time sample).selected ⊆ (run m horizon (time + 3) sample).physical.mainReserved := by
  obtain ⟨b, hb, hinvariant⟩ := eventually_run_invariant a ha haUpper
  obtain ⟨c, _, hprepare⟩ := eventually_prepareSplit_succeeds a ha
  refine ⟨max b c, hb.trans (le_max_left _ _), ?_⟩
  intro m hm horizon time sample hphase
  have hbm : b ≤ m := (le_max_left _ _).trans hm
  have hcm : c ≤ m := (le_max_right _ _).trans hm
  have hm1 := hb.trans hbm
  obtain ⟨invariant⟩ := hinvariant m hbm horizon time sample
  obtain ⟨parent, batch, selected, next, before⟩ := invariant.readiness.height hphase
  obtain ⟨reply₁, step₁⟩ := run_succ_step m horizon time sample
  rw [step, hphase] at step₁
  obtain ⟨row₁, row₁eq, phase₁, _, _⟩ := invariant.certificate.finishHeight_ready hm1 parent
    invariant.frame.primary_active batch selected next before (reply₁.getD 0)
  have firstPhase : (run m horizon (time + 1) sample).phase = .prepareSplit := by rw [step₁]; exact phase₁
  have firstSelected : (run m horizon (time + 1) sample).selected = (run m horizon time sample).selected := by
    rw [step₁]
    exact (finishHeight_selected_parent _ _).1
  have firstParent : (run m horizon (time + 1) sample).parent = none := by
    rw [step₁, (finishHeight_selected_parent _ _).2]
    exact parent
  obtain ⟨invariant₁⟩ := hinvariant m hbm horizon (time + 1) sample
  obtain ⟨row, hrow, ready⟩ := invariant₁.readiness.cut (Or.inl firstPhase)
  have hprep := hprepare m hcm _ invariant₁.certificate row hrow ready
  obtain ⟨reply₂, step₂⟩ := run_succ_step m horizon (time + 1) sample
  rw [step, firstPhase, hprep] at step₂
  have secondEq : run m horizon (time + 2) sample = {run m horizon (time + 1) sample with phase := .split} := by
    simpa only [Nat.add_assoc] using step₂
  have secondPhase : (run m horizon (time + 2) sample).phase = .split := by rw [secondEq]
  have secondParent : (run m horizon (time + 2) sample).parent = none := by rw [secondEq]; exact firstParent
  have secondSelected : (run m horizon (time + 2) sample).selected = (run m horizon time sample).selected := by
    rw [secondEq]; exact firstSelected
  obtain ⟨invariant₂⟩ := hinvariant m hbm horizon (time + 2) sample
  obtain ⟨row₂, hrow₂, ready₂⟩ := invariant₂.readiness.cut (Or.inr secondPhase)
  have hmembers := (run_main_row_members hm1 (sample := sample) (Or.inr secondPhase) secondParent row₂ hrow₂).1
  obtain ⟨reply₃, step₃⟩ := run_succ_step m horizon (time + 2) sample
  rw [step, secondPhase] at step₃
  have thirdEq : run m horizon (time + 3) sample = finishSplit (run m horizon (time + 2) sample) (reply₃.getD 0) := by
    simpa only [Nat.add_assoc] using step₃
  refine ⟨firstPhase, secondPhase, ?_, ?_⟩
  · rw [thirdEq]
    exact (ready₂.finish_values hrow₂ _).1
  · rw [thirdEq, rowReady_finish_mainReserved ready₂ hrow₂ secondParent _, hmembers, secondSelected]
    exact Finset.subset_union_right

/-- At a real height query the current selected indices are all at or after
the cursor, while every earlier main reservation is strictly before it. -/
theorem invariant_height_group_order {m : ℕ} {a : ℝ} {runtime : State}
    (invariant : Invariant m a runtime) (hphase : runtime.phase = .height) :
    (∀ index ∈ runtime.selected, runtime.physical.cursor ≤ index) ∧
      (∀ index ∈ runtime.physical.mainReserved, index < runtime.physical.cursor) := by
  obtain ⟨_, batch, hselected, _, hbefore⟩ := invariant.readiness.height hphase
  refine ⟨?_, hbefore⟩
  intro index hi
  rw [hselected] at hi
  exact (batch.member_bounds hi).1

/-- Different actual height queries select disjoint index sets. -/
theorem eventually_run_height_groups_disjoint (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ horizon sample first later,
      first < later → (run m horizon first sample).phase = .height →
      (run m horizon later sample).phase = .height →
      Disjoint (run m horizon first sample).selected (run m horizon later sample).selected := by
  obtain ⟨b, hb, hinvariant⟩ := eventually_run_invariant a ha haUpper
  obtain ⟨c, _, hcommit⟩ := eventually_height_group_committed a ha haUpper
  refine ⟨max b c, hb.trans (le_max_left _ _), ?_⟩
  intro m hm horizon sample first later hlt hfirst hlater
  have hbm : b ≤ m := (le_max_left _ _).trans hm
  have hcm : c ≤ m := (le_max_right _ _).trans hm
  have hc := hcommit m hcm horizon first sample hfirst
  have htime : first + 3 ≤ later := by
    by_contra hnot
    have he : later = first + 1 ∨ later = first + 2 := by omega
    rcases he with rfl | rfl
    · rw [hc.1] at hlater
      cases hlater
    · rw [hc.2.1] at hlater
      cases hlater
  have hreserved := hc.2.2.2.trans (run_mainReserved_mono m horizon sample htime)
  obtain ⟨invariant⟩ := hinvariant m hbm horizon later sample
  have horder := invariant_height_group_order invariant hlater
  exact Finset.disjoint_left.mpr (fun index hearly hlate =>
    Nat.not_lt_of_ge (horder.1 index hlate) (horder.2 index (hreserved hearly)))

/-- The ordering statement with every actual-run invariant discharged. -/
theorem eventually_run_height_group_order (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ horizon time sample,
      (run m horizon time sample).phase = .height →
      (∀ index ∈ (run m horizon time sample).selected, (run m horizon time sample).physical.cursor ≤ index) ∧
      (∀ index ∈ (run m horizon time sample).physical.mainReserved, index < (run m horizon time sample).physical.cursor) := by
  obtain ⟨m₀, hm₀, hinvariant⟩ := eventually_run_invariant a ha haUpper
  refine ⟨m₀, hm₀, ?_⟩
  intro m hm horizon time sample hphase
  obtain ⟨invariant⟩ := hinvariant m hm horizon time sample
  exact invariant_height_group_order invariant hphase

/-- Symmetric pairwise form suitable for finite lists of query times. -/
theorem eventually_run_height_groups_pairwise (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ horizon sample,
      Pairwise (fun first later =>
        (run m horizon first sample).phase = .height → (run m horizon later sample).phase = .height →
        Disjoint (run m horizon first sample).selected (run m horizon later sample).selected) := by
  obtain ⟨m₀, hm₀, hdisjoint⟩ := eventually_run_height_groups_disjoint a ha haUpper
  refine ⟨m₀, hm₀, ?_⟩
  intro m hm horizon sample first later hne hfirst hlater
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hdisjoint m hm horizon sample first later hlt hfirst hlater
  · exact (hdisjoint m hm horizon sample later first hgt hlater hfirst).symm

end

end TailPacking.ConstructionRuntime

namespace TailPacking.RuntimeMain

open Set ConstructionRuntime ConstructionRuntimeMeasurability

noncomputable section

/-- Direct interface for the existing query-filtration main-group theorem. -/
theorem eventually_members_pairwiseDisjoint (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ horizon time sample,
      (↑(Finset.range time) : Set ℕ).PairwiseDisjoint (fun j =>
        members m horizon j (AdaptiveQueries.history (runtimePolicy m horizon) j sample)) := by
  obtain ⟨m₀, hm₀, hdisjoint⟩ := eventually_run_height_groups_pairwise a ha haUpper
  refine ⟨m₀, hm₀, ?_⟩
  intro m hm horizon time sample first _ later _ hne
  change Disjoint (stateMembers (run m horizon first sample)) (stateMembers (run m horizon later sample))
  by_cases hfirst : (run m horizon first sample).phase = .height
  · by_cases hlater : (run m horizon later sample).phase = .height
    · simp only [stateMembers, if_pos hfirst, if_pos hlater]
      exact hdisjoint m hm horizon sample hne hfirst hlater
    · simp only [stateMembers, if_pos hfirst, if_neg hlater, Finset.disjoint_empty_right]
  · simp only [stateMembers, if_neg hfirst, Finset.disjoint_empty_left]

end

end TailPacking.RuntimeMain
