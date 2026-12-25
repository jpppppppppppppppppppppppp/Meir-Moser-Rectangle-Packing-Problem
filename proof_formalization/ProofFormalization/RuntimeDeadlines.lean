import ProofFormalization.RuntimeLabels

/-! Every registered task is checked at its true allocation deadline,
including tasks which have not yet acquired an assigned member. -/

namespace TailPacking.ConstructionRuntime

open Set PackingState Scheduling

noncomputable section

def ReadyAt (job : JobRecord) (N : ℕ) : Prop :=
  job.assignment.isSome ∨ N < Jobs.windowFirst job.height

def QueueChecked (state : State) : Prop :=
  ∀ key ∈ state.physical.registry.registered, key ∉ state.allocationQueue →
    ReadyAt (state.physical.registry.records key) state.physical.cursor

def AllDueAssigned (state : State) : Prop :=
  ∀ key ∈ state.physical.registry.registered,
    ReadyAt (state.physical.registry.records key) state.physical.cursor

def BeforeCut (phase : Phase) : Prop :=
  phase = .selectRow ∨ phase = .height ∨ phase = .prepareSplit ∨ phase = .split

structure DeadlineChecks (state : State) : Prop where
  queue : state.phase = .allocations → QueueChecked state
  before_cut : BeforeCut state.phase → AllDueAssigned state

theorem readyAt_assign (job : JobRecord) (assigned : Finset ℕ) (N : ℕ) :
    ReadyAt (job.assign assigned) N := by
  exact Or.inl rfl

theorem allDueAssigned_deadlinesChecked {state : State} (h : AllDueAssigned state) :
    state.physical.registry.DeadlinesChecked state.physical.cursor := by
  intro key hkey _ hnone
  rcases h key hkey with hsome | hfuture
  · simp [hnone] at hsome
  · exact hfuture

theorem queueChecked_nil {state : State} (h : QueueChecked state)
    (hqueue : state.allocationQueue = []) : AllDueAssigned state := by
  intro key hkey
  apply h key hkey
  simp [hqueue]

theorem checkAllocation_outcome (m : ℕ) (state : State) (key : PieceId) :
    (checkAllocation m state key = state ∧ ReadyAt (state.physical.registry.records key) state.physical.cursor) ∨
    (∃ assigned : Finset ℕ, checkAllocation m state key =
      { state with physical := state.physical.commitAssignment key assigned }) ∨
    (∃ reason : Failure, checkAllocation m state key = fail state reason) := by
  unfold checkAllocation
  dsimp only
  split
  · rename_i hready
    exact Or.inl ⟨rfl, hready⟩
  · split
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · split
      · exact Or.inr (Or.inl ⟨_, rfl⟩)
      · exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem deadlineChecks_of_other_phase (state : State)
    (hqueue : state.phase ≠ .allocations) (hcut : ¬ BeforeCut state.phase) : DeadlineChecks state := by
  exact ⟨fun h => False.elim (hqueue h), fun h => False.elim (hcut h)⟩

theorem deadlineChecks_failure (state : State) (reason : Failure) : DeadlineChecks (fail state reason) := by
  apply deadlineChecks_of_other_phase
  · simp [fail]
  · simp [BeforeCut, fail]

theorem initial_deadlineChecks (m : ℕ) : DeadlineChecks (initial m) := by
  apply deadlineChecks_of_other_phase
  · simp [initial]
  · simp [BeforeCut, initial]

theorem checkAllocation_pop_deadlineChecks (m : ℕ) (state : State) (key : PieceId) (rest : List PieceId)
    (hphase : state.phase = .allocations) (hqueue : state.allocationQueue = key :: rest)
    (hchecked : QueueChecked state) :
    DeadlineChecks (checkAllocation m { state with allocationQueue := rest } key) := by
  let popped : State := { state with allocationQueue := rest }
  have hp : popped.phase = .allocations := hphase
  rcases checkAllocation_outcome m popped key with ⟨heq, hready⟩ | ⟨assigned, heq⟩ | ⟨reason, heq⟩
  · rw [heq]
    refine ⟨fun _ => ?_, ?_⟩
    · intro other hother hnot
      by_cases hsame : other = key
      · subst other
        exact hready
      · apply hchecked other hother
        rw [hqueue]
        simpa only [List.mem_cons, not_or] using ⟨hsame, hnot⟩
    · intro hcut
      simp [BeforeCut, hp] at hcut
  · rw [heq]
    refine ⟨fun _ => ?_, ?_⟩
    · intro other hother hnot
      by_cases hsame : other = key
      · subst other
        change ReadyAt ((state.physical.registry.assign key assigned).records key) state.physical.cursor
        rw [Registry.assign_record]
        exact readyAt_assign _ _ _
      · change ReadyAt ((state.physical.registry.assign key assigned).records other) state.physical.cursor
        rw [Registry.assign_other_record _ _ _ hsame]
        apply hchecked other hother
        rw [hqueue]
        simpa only [List.mem_cons, not_or] using ⟨hsame, hnot⟩
    · intro hcut
      change BeforeCut popped.phase at hcut
      simp [BeforeCut, hp] at hcut
  · rw [heq]
    exact deadlineChecks_failure _ _

theorem checkLoads_deadlineChecks (state : State) : DeadlineChecks (checkLoads state) := by
  unfold checkLoads
  split
  · exact deadlineChecks_failure _ _
  · split
    · exact deadlineChecks_failure _ _
    · refine ⟨fun _ => ?_, ?_⟩
      · intro key hkey hnot
        exact False.elim (hnot (Finset.mem_toList.mpr hkey))
      · intro hcut
        simp [BeforeCut] at hcut

theorem allDueAssigned_deadlineChecks {state : State} (h : AllDueAssigned state) : DeadlineChecks state :=
  ⟨fun _ key hkey _ => h key hkey, fun _ => h⟩

theorem deadlineChecks_of_high_rank (state : State) (h : 7 ≤ phaseRank state.phase) : DeadlineChecks state := by
  apply deadlineChecks_of_other_phase
  · intro hphase
    simp [hphase, phaseRank] at h
  · rintro (hphase | hphase | hphase | hphase) <;> simp [hphase, phaseRank] at h

theorem finishQuotas_deadlineChecks (m : ℕ) (state : State) : DeadlineChecks (finishQuotas m state) := by
  unfold finishQuotas
  split
  · apply deadlineChecks_of_other_phase <;> simp [cacheBad, BeforeCut]
  · split <;> apply deadlineChecks_of_other_phase <;> simp [cacheBad, BeforeCut]

theorem finishPermutation_deadlineChecks (m : ℕ) (state : State) (mark : ℝ) :
    DeadlineChecks (finishPermutation m state mark) := by
  unfold finishPermutation
  split <;> apply deadlineChecks_of_other_phase <;> simp [cacheBad, BeforeCut]

theorem selectRow_allDueAssigned {state : State} (h : AllDueAssigned state) (m : ℕ) :
    AllDueAssigned (selectRow m state) := by
  classical
  simp only [selectRow, chooseMain, chooseInherited, fail]
  repeat' split
  all_goals exact h

theorem finishHeight_allDueAssigned {state : State} (h : AllDueAssigned state) (mark : ℝ) :
    AllDueAssigned (finishHeight state mark) := by
  unfold finishHeight
  dsimp only
  split <;> exact h

theorem prepareSplit_allDueAssigned {state : State} (h : AllDueAssigned state) :
    AllDueAssigned (prepareSplit state) := by
  unfold prepareSplit
  split
  · exact h
  · split_ifs <;> exact h

theorem step_deadlineChecks (m horizon : ℕ) (state : State) (reply : QueryMachine.Reply)
    (h : DeadlineChecks state) : DeadlineChecks (step m horizon state reply) := by
  classical
  cases hphase : state.phase <;> simp only [step, hphase]
  · split <;> apply deadlineChecks_of_other_phase <;> simp [BeforeCut]
  · cases hnext : RevealSchedule.nextDue m state.physical.cursor state.cached with
    | none => apply deadlineChecks_of_other_phase <;> simp [BeforeCut]
    | some bin => apply deadlineChecks_of_other_phase <;> simp [prepareQuota, BeforeCut]
  · cases hqueue : state.quotaQueue with
    | nil => exact finishQuotas_deadlineChecks m state
    | cons key rest => apply deadlineChecks_of_other_phase <;> simp [BeforeCut]
  · exact finishPermutation_deadlineChecks m state _
  · exact checkLoads_deadlineChecks state
  · cases hqueue : state.allocationQueue with
    | nil =>
      have hall := queueChecked_nil (state := state) (h.queue hphase) hqueue
      exact allDueAssigned_deadlineChecks hall
    | cons key rest =>
      simpa only [hphase] using checkAllocation_pop_deadlineChecks m state key rest hphase hqueue (h.queue hphase)
  · exact allDueAssigned_deadlineChecks (selectRow_allDueAssigned (h.before_cut (Or.inl hphase)) m)
  · exact allDueAssigned_deadlineChecks
      (finishHeight_allDueAssigned (h.before_cut (Or.inr (Or.inl hphase))) _)
  · exact allDueAssigned_deadlineChecks
      (prepareSplit_allDueAssigned (h.before_cut (Or.inr (Or.inr (Or.inl hphase)))))
  · exact deadlineChecks_of_high_rank _ (finishSplit_rank state _)
  · split <;> apply deadlineChecks_of_other_phase <;> simp [BeforeCut, fail]
  · exact h
  · exact h

theorem run_deadlineChecks (m horizon time : ℕ) (sample : AdaptiveQueries.Sample) :
    DeadlineChecks (run m horizon time sample) := by
  induction time with
  | zero => exact initial_deadlineChecks m
  | succ time ih =>
    unfold run
    rw [QueryMachine.machineState_succ]
    exact step_deadlineChecks m horizon _ _ ih

theorem run_beforeCut_deadlinesChecked {m horizon time : ℕ} {sample : AdaptiveQueries.Sample}
    (hphase : BeforeCut (run m horizon time sample).phase) :
    (run m horizon time sample).physical.registry.DeadlinesChecked (run m horizon time sample).physical.cursor :=
  allDueAssigned_deadlinesChecked ((run_deadlineChecks m horizon time sample).before_cut hphase)

end

end TailPacking.ConstructionRuntime
