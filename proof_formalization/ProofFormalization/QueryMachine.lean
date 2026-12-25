import ProofFormalization.UnreadPools

/-! A measurable cached query machine. Business coordinates are even; odd
coordinates supply fresh padding after a cache hit or completion. -/

namespace TailPacking.QueryMachine

open MeasureTheory ProbabilityTheory

noncomputable section

abbrev Command := Option ℕ
abbrev Reply := Option ℝ

instance commandMeasurableSpace : MeasurableSpace Command := ⊤

instance replyMeasurableSpace : MeasurableSpace Reply :=
  MeasurableSpace.comap (Equiv.optionEquivSumPUnit.{0, 0} ℝ)
    (inferInstance : MeasurableSpace (ℝ ⊕ PUnit))

theorem measurable_reply_some : Measurable (some : ℝ → Reply) := by
  apply measurable_comap_iff.mpr
  exact measurable_inl

def businessKey (key : ℕ) : ℕ := 2 * key

def cacheHit {time : ℕ} (transcript : AdaptiveQueries.History time) (key : ℕ) : Prop :=
  ∃ index, (transcript index).1 = key

def cachedValue : (time : ℕ) → AdaptiveQueries.History time → ℕ → ℝ → ℝ
  | 0, _, _, fallback => fallback
  | time + 1, transcript, key, fallback =>
      if (transcript (Fin.last time)).1 = key then (transcript (Fin.last time)).2
      else cachedValue time (fun index => transcript index.castSucc) key fallback

def dummyKey {time : ℕ} (transcript : AdaptiveQueries.History time) : ℕ :=
  2 * (1 + ∑ index, (transcript index).1) + 1

theorem dummyKey_gt {time : ℕ} (transcript : AdaptiveQueries.History time) (index : Fin time) :
    (transcript index).1 < dummyKey transcript := by
  have hle : (transcript index).1 ≤ ∑ j, (transcript j).1 :=
    Finset.single_le_sum (f := fun j => (transcript j).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ index)
  unfold dummyKey
  omega

theorem dummyKey_ne_businessKey {time : ℕ} (transcript : AdaptiveQueries.History time) (key : ℕ) :
    dummyKey transcript ≠ businessKey key := by
  unfold dummyKey businessKey
  omega

theorem businessKey_injective : Function.Injective businessKey := by
  intro left right h
  unfold businessKey at h
  omega

theorem measurable_cacheHit {time : ℕ} (key : ℕ) :
    MeasurableSet {transcript : AdaptiveQueries.History time | cacheHit transcript key} := by
  unfold cacheHit
  rw [Set.setOf_exists]
  exact MeasurableSet.iUnion (fun index =>
    ((measurable_pi_apply index).fst) (measurableSet_singleton key))

theorem measurable_cachedValue (time : ℕ) (key : ℕ) :
    Measurable (fun input : AdaptiveQueries.History time × ℝ =>
      cachedValue time input.1 key input.2) := by
  induction time with
  | zero => exact measurable_snd
  | succ time ih =>
      have hlastKey : Measurable (fun input : AdaptiveQueries.History (time + 1) × ℝ =>
          (input.1 (Fin.last time)).1) :=
        ((measurable_pi_apply (Fin.last time)).comp measurable_fst).fst
      have hlastValue : Measurable (fun input : AdaptiveQueries.History (time + 1) × ℝ =>
          (input.1 (Fin.last time)).2) :=
        ((measurable_pi_apply (Fin.last time)).comp measurable_fst).snd
      have hprevious : Measurable (fun input : AdaptiveQueries.History (time + 1) × ℝ =>
          ((fun index : Fin time => input.1 index.castSucc), input.2)) :=
        (measurable_pi_iff.mpr (fun index => (measurable_pi_apply index.castSucc).comp measurable_fst)).prodMk
          measurable_snd
      exact Measurable.ite (hlastKey (measurableSet_singleton key)) hlastValue (ih.comp hprevious)

theorem measurable_dummyKey (time : ℕ) :
    Measurable (dummyKey : AdaptiveQueries.History time → ℕ) := by
  unfold dummyKey
  fun_prop

def chooseKey {time : ℕ} (transcript : AdaptiveQueries.History time) (command : Command) : ℕ :=
  by
    classical
    exact match command with
    | none => dummyKey transcript
    | some key => if cacheHit transcript (businessKey key) then dummyKey transcript else businessKey key

def reply {time : ℕ} (transcript : AdaptiveQueries.History time) (command : Command)
    (newMark : ℝ) : Reply :=
  match command with
  | none => none
  | some key => some (cachedValue time transcript (businessKey key) newMark)

theorem chooseKey_fresh {time : ℕ} (transcript : AdaptiveQueries.History time)
    (command : Command) (index : Fin time) : (transcript index).1 ≠ chooseKey transcript command := by
  cases command with
  | none => exact (dummyKey_gt transcript index).ne
  | some key =>
      simp only [chooseKey]
      split_ifs with hhit
      · exact (dummyKey_gt transcript index).ne
      · intro heq
        exact hhit ⟨index, heq⟩

theorem measurable_chooseKey (time : ℕ) :
    Measurable (fun input : Command × AdaptiveQueries.History time => chooseKey input.2 input.1) := by
  apply measurable_from_prod_countable_right
  intro command
  cases command with
  | none => exact measurable_dummyKey time
  | some key =>
      exact Measurable.ite (measurable_cacheHit (businessKey key)) (measurable_dummyKey time)
        measurable_const

theorem measurable_reply (time : ℕ) :
    Measurable (fun input : Command × (AdaptiveQueries.History time × ℝ) =>
      reply input.2.1 input.1 input.2.2) := by
  apply measurable_from_prod_countable_right
  intro command
  cases command with
  | none => exact measurable_const
  | some key => exact measurable_reply_some.comp (measurable_cachedValue time (businessKey key))

abbrev Decision := (time : ℕ) → AdaptiveQueries.History time → Command

def policy (decision : Decision) : AdaptiveQueries.Policy :=
  fun time transcript => chooseKey transcript (decision time transcript)

theorem measurable_policy (decision : Decision)
    (hdecision : ∀ time, Measurable (decision time)) (time : ℕ) :
    Measurable (policy decision time) :=
  (measurable_chooseKey time).comp ((hdecision time).prodMk measurable_id)

theorem policy_fresh (decision : Decision) (time : ℕ) :
    AdaptiveQueries.FreshAt (policy decision) time := by
  intro sample index
  exact chooseKey_fresh _ _ index

theorem policy_nextMark_law (decision : Decision)
    (hdecision : ∀ time, Measurable (decision time)) (time : ℕ) :
    AdaptiveQueries.sampleLaw.map (AdaptiveQueries.nextMark (policy decision) time) =
      AdaptiveQueries.uniformLaw :=
  AdaptiveQueries.nextMark_uniformLaw (policy decision) (measurable_policy decision hdecision)
    time (policy_fresh decision time)

theorem policy_history_indep_nextMark (decision : Decision)
    (hdecision : ∀ time, Measurable (decision time)) (time : ℕ) :
    IndepFun (AdaptiveQueries.history (policy decision) time)
      (AdaptiveQueries.nextMark (policy decision) time) AdaptiveQueries.sampleLaw :=
  AdaptiveQueries.history_indep_nextMark (policy decision) (measurable_policy decision hdecision)
    time (policy_fresh decision time)

def actualReply (decision : Decision) (time : ℕ) (sample : AdaptiveQueries.Sample) : Reply :=
  reply (AdaptiveQueries.history (policy decision) time sample)
    (decision time (AdaptiveQueries.history (policy decision) time sample))
    (AdaptiveQueries.nextMark (policy decision) time sample)

theorem measurable_actualReply (decision : Decision)
    (hdecision : ∀ time, Measurable (decision time)) (time : ℕ) :
    Measurable (actualReply decision time) := by
  have hh := AdaptiveQueries.measurable_history (policy decision)
    (measurable_policy decision hdecision) time
  exact (measurable_reply time).comp (((hdecision time).comp hh).prodMk
    (hh.prodMk (AdaptiveQueries.measurable_nextMark (policy decision)
      (measurable_policy decision hdecision) time)))

/-- Read the finite transcript into a state. This recursion is defined on all
transcripts, so measurability does not presuppose that the transcript is valid. -/
def foldState {State : Type*} (initial : State) (command : State → Command)
    (step : State → Reply → State) : (time : ℕ) → AdaptiveQueries.History time → State
  | 0, _ => initial
  | time + 1, transcript =>
      let previous := fun index : Fin time => transcript index.castSucc
      let old := foldState initial command step time previous
      step old (reply previous (command old) (transcript (Fin.last time)).2)

theorem measurable_foldState {State : Type*} [MeasurableSpace State]
    (initial : State) (command : State → Command) (step : State → Reply → State)
    (hcommand : Measurable command) (hstep : Measurable (Function.uncurry step)) (time : ℕ) :
    Measurable (foldState initial command step time) := by
  induction time with
  | zero => exact measurable_const
  | succ time ih =>
      have hprevious : Measurable (fun transcript : AdaptiveQueries.History (time + 1) =>
          fun index : Fin time => transcript index.castSucc) :=
        measurable_pi_iff.mpr (fun index => measurable_pi_apply index.castSucc)
      have hold := ih.comp hprevious
      have hnew : Measurable (fun transcript : AdaptiveQueries.History (time + 1) =>
          (transcript (Fin.last time)).2) := (measurable_pi_apply (Fin.last time)).snd
      have hreply := (measurable_reply time).comp ((hcommand.comp hold).prodMk
        (hprevious.prodMk hnew))
      exact hstep.comp (hold.prodMk hreply)

def stateDecision {State : Type*} (initial : State) (command : State → Command)
    (step : State → Reply → State) : Decision :=
  fun time transcript => command (foldState initial command step time transcript)

theorem measurable_stateDecision {State : Type*} [MeasurableSpace State]
    (initial : State) (command : State → Command) (step : State → Reply → State)
    (hcommand : Measurable command) (hstep : Measurable (Function.uncurry step)) (time : ℕ) :
    Measurable (stateDecision initial command step time) :=
  hcommand.comp (measurable_foldState initial command step hcommand hstep time)

def machineState {State : Type*} (initial : State) (command : State → Command)
    (step : State → Reply → State) (time : ℕ) (sample : AdaptiveQueries.Sample) : State :=
  foldState initial command step time
    (AdaptiveQueries.history (policy (stateDecision initial command step)) time sample)

theorem machineState_zero {State : Type*} (initial : State) (command : State → Command)
    (step : State → Reply → State) (sample : AdaptiveQueries.Sample) :
    machineState initial command step 0 sample = initial := rfl

theorem machineState_succ {State : Type*} (initial : State) (command : State → Command)
    (step : State → Reply → State) (time : ℕ) (sample : AdaptiveQueries.Sample) :
    machineState initial command step (time + 1) sample =
      step (machineState initial command step time sample)
        (actualReply (stateDecision initial command step) time sample) := by
  unfold machineState
  simp only [foldState, AdaptiveQueries.history_castSucc, AdaptiveQueries.history_last]
  rfl

theorem measurable_machineState {State : Type*} [MeasurableSpace State]
    (initial : State) (command : State → Command) (step : State → Reply → State)
    (hcommand : Measurable command) (hstep : Measurable (Function.uncurry step)) (time : ℕ) :
    Measurable (machineState initial command step time) :=
  (measurable_foldState initial command step hcommand hstep time).comp
    (AdaptiveQueries.measurable_history (policy (stateDecision initial command step))
      (measurable_policy _ (measurable_stateDecision initial command step hcommand hstep)) time)

theorem cachedValue_of_no_hit (time : ℕ) (transcript : AdaptiveQueries.History time)
    (key : ℕ) (fallback : ℝ) (hmiss : ¬ cacheHit transcript key) :
    cachedValue time transcript key fallback = fallback := by
  induction time with
  | zero => rfl
  | succ time ih =>
      have hlast : (transcript (Fin.last time)).1 ≠ key := fun h => hmiss ⟨Fin.last time, h⟩
      have hprevious : ¬ cacheHit (fun index : Fin time => transcript index.castSucc) key := by
        rintro ⟨index, heq⟩
        exact hmiss ⟨index.castSucc, heq⟩
      simp only [cachedValue, if_neg hlast]
      exact ih _ hprevious

theorem cachedValue_of_consistent (time : ℕ) (transcript : AdaptiveQueries.History time)
    (key : ℕ) (fallback value : ℝ)
    (hconsistent : ∀ index, (transcript index).1 = key → (transcript index).2 = value)
    (hhit : cacheHit transcript key) : cachedValue time transcript key fallback = value := by
  induction time with
  | zero => obtain ⟨index, _⟩ := hhit; exact Fin.elim0 index
  | succ time ih =>
      by_cases hlast : (transcript (Fin.last time)).1 = key
      · simp only [cachedValue, if_pos hlast]
        exact hconsistent (Fin.last time) hlast
      · have hprevious : cacheHit (fun index : Fin time => transcript index.castSucc) key := by
          obtain ⟨index, heq⟩ := hhit
          induction index using Fin.lastCases with
          | last => exact False.elim (hlast heq)
          | cast index => exact ⟨index, heq⟩
        simp only [cachedValue, if_neg hlast]
        exact ih _ (fun index => hconsistent index.castSucc) hprevious

theorem history_entry_value (queryPolicy : AdaptiveQueries.Policy) (time : ℕ)
    (sample : AdaptiveQueries.Sample) (index : Fin time) :
    (AdaptiveQueries.history queryPolicy time sample index).2 =
      sample (AdaptiveQueries.history queryPolicy time sample index).1 := by
  induction time with
  | zero => exact Fin.elim0 index
  | succ time ih =>
      induction index using Fin.lastCases with
      | last => simp only [AdaptiveQueries.history_last]; rfl
      | cast index => simpa only [AdaptiveQueries.history_castSucc] using ih index

theorem cachedValue_actual (queryPolicy : AdaptiveQueries.Policy) (time : ℕ)
    (sample : AdaptiveQueries.Sample) (key : ℕ) (fallback : ℝ)
    (hhit : cacheHit (AdaptiveQueries.history queryPolicy time sample) key) :
    cachedValue time (AdaptiveQueries.history queryPolicy time sample) key fallback = sample key := by
  apply cachedValue_of_consistent _ _ _ _ _ _ hhit
  intro index hkey
  rw [history_entry_value, hkey]

/-- Every logical query returns its true business coordinate. Cache hits use the
stored value, and the simultaneously read padding mark is ignored. -/
theorem actualReply_query (decision : Decision) (time : ℕ) (sample : AdaptiveQueries.Sample)
    (key : ℕ) (hcommand : decision time
      (AdaptiveQueries.history (policy decision) time sample) = some key) :
    actualReply decision time sample = some (sample (businessKey key)) := by
  unfold actualReply
  rw [hcommand]
  simp only [reply]
  congr 1
  by_cases hhit : cacheHit (AdaptiveQueries.history (policy decision) time sample) (businessKey key)
  · exact cachedValue_actual _ _ _ _ _ hhit
  · rw [cachedValue_of_no_hit _ _ _ _ hhit]
    change sample (chooseKey (AdaptiveQueries.history (policy decision) time sample)
      (decision time (AdaptiveQueries.history (policy decision) time sample))) = _
    rw [hcommand]
    simp only [chooseKey, if_neg hhit]

theorem actualReply_done (decision : Decision) (time : ℕ) (sample : AdaptiveQueries.Sample)
    (hcommand : decision time (AdaptiveQueries.history (policy decision) time sample) = none) :
    actualReply decision time sample = none := by
  unfold actualReply
  rw [hcommand]
  rfl

theorem cache_hit_uses_dummy (decision : Decision) (time : ℕ) (sample : AdaptiveQueries.Sample)
    (key : ℕ) (hcommand : decision time
      (AdaptiveQueries.history (policy decision) time sample) = some key)
    (hhit : cacheHit (AdaptiveQueries.history (policy decision) time sample) (businessKey key)) :
    AdaptiveQueries.nextKey (policy decision) time sample =
      dummyKey (AdaptiveQueries.history (policy decision) time sample) := by
  change chooseKey _ (decision time _) = _
  rw [hcommand]
  simp only [chooseKey, if_pos hhit]

theorem cache_miss_reads_business (decision : Decision) (time : ℕ) (sample : AdaptiveQueries.Sample)
    (key : ℕ) (hcommand : decision time
      (AdaptiveQueries.history (policy decision) time sample) = some key)
    (hmiss : ¬ cacheHit (AdaptiveQueries.history (policy decision) time sample) (businessKey key)) :
    AdaptiveQueries.nextKey (policy decision) time sample = businessKey key := by
  change chooseKey _ (decision time _) = _
  rw [hcommand]
  simp only [chooseKey, if_neg hmiss]

theorem done_uses_dummy (decision : Decision) (time : ℕ) (sample : AdaptiveQueries.Sample)
    (hcommand : decision time (AdaptiveQueries.history (policy decision) time sample) = none) :
    AdaptiveQueries.nextKey (policy decision) time sample =
      dummyKey (AdaptiveQueries.history (policy decision) time sample) := by
  change chooseKey _ (decision time _) = _
  rw [hcommand]
  rfl

/-- The state recurrence agrees with direct access to the business-coordinate
sample, even for repeated queries. Thus padding does not change program output. -/
theorem machineState_query_step {State : Type*} (initial : State) (command : State → Command)
    (step : State → Reply → State) (time : ℕ) (sample : AdaptiveQueries.Sample) (key : ℕ)
    (hcommand : command (machineState initial command step time sample) = some key) :
    machineState initial command step (time + 1) sample =
      step (machineState initial command step time sample) (some (sample (businessKey key))) := by
  rw [machineState_succ, actualReply_query _ _ _ key hcommand]

theorem machineState_done_step {State : Type*} (initial : State) (command : State → Command)
    (step : State → Reply → State) (time : ℕ) (sample : AdaptiveQueries.Sample)
    (hcommand : command (machineState initial command step time sample) = none) :
    machineState initial command step (time + 1) sample =
      step (machineState initial command step time sample) none := by
  rw [machineState_succ, actualReply_done _ _ _ hcommand]

theorem chooseKey_eq_business_iff {time : ℕ} (transcript : AdaptiveQueries.History time)
    (command : Command) (key : ℕ) :
    chooseKey transcript command = businessKey key ↔
      command = some key ∧ ¬ cacheHit transcript (businessKey key) := by
  classical
  cases command with
  | none => simp [chooseKey, dummyKey_ne_businessKey]
  | some requested =>
      by_cases hhit : cacheHit transcript (businessKey requested)
      · simp only [chooseKey, if_pos hhit]
        constructor
        · intro heq
          exact False.elim (dummyKey_ne_businessKey transcript key heq)
        · rintro ⟨hkey, hmiss⟩
          cases hkey
          exact False.elim (hmiss hhit)
      · simp only [chooseKey, if_neg hhit, Option.some.injEq]
        constructor
        · intro heq
          have hkey := businessKey_injective heq
          subst requested
          exact ⟨rfl, hhit⟩
        · rintro ⟨rfl, _⟩
          rfl

theorem cacheHit_history_succ (queryPolicy : AdaptiveQueries.Policy) (time : ℕ)
    (sample : AdaptiveQueries.Sample) (key : ℕ) :
    cacheHit (AdaptiveQueries.history queryPolicy (time + 1) sample) key ↔
      cacheHit (AdaptiveQueries.history queryPolicy time sample) key ∨
        AdaptiveQueries.nextKey queryPolicy time sample = key := by
  constructor
  · rintro ⟨index, hkey⟩
    induction index using Fin.lastCases with
    | last => exact Or.inr (by simpa only [AdaptiveQueries.history_last] using hkey)
    | cast index => exact Or.inl ⟨index, by simpa only [AdaptiveQueries.history_castSucc] using hkey⟩
  · rintro (⟨index, hkey⟩ | hkey)
    · exact ⟨index.castSucc, by simpa only [AdaptiveQueries.history_castSucc] using hkey⟩
    · exact ⟨Fin.last time, by simpa only [AdaptiveQueries.history_last] using hkey⟩

theorem exists_fin_cast_last (time : ℕ) (predicate : Fin (time + 1) → Prop) :
    (∃ index, predicate index) ↔
      (∃ index : Fin time, predicate index.castSucc) ∨ predicate (Fin.last time) := by
  constructor
  · rintro ⟨index, h⟩
    induction index using Fin.lastCases with
    | last => exact Or.inr h
    | cast index => exact Or.inl ⟨index, h⟩
  · rintro (⟨index, h⟩ | h)
    · exact ⟨index.castSucc, h⟩
    · exact ⟨Fin.last time, h⟩

/-- A business key is in the cache exactly when the program has previously
requested it. Padding never causes a false cache hit. -/
theorem cacheHit_iff_previously_requested (decision : Decision) (time : ℕ)
    (sample : AdaptiveQueries.Sample) (key : ℕ) :
    cacheHit (AdaptiveQueries.history (policy decision) time sample) (businessKey key) ↔
      ∃ index : Fin time, decision index.val
        (AdaptiveQueries.history (policy decision) index.val sample) = some key := by
  induction time with
  | zero => simp [cacheHit]
  | succ time ih =>
      rw [cacheHit_history_succ, exists_fin_cast_last]
      change (cacheHit (AdaptiveQueries.history (policy decision) time sample) (businessKey key) ∨
        chooseKey (AdaptiveQueries.history (policy decision) time sample)
          (decision time (AdaptiveQueries.history (policy decision) time sample)) = businessKey key) ↔ _
      rw [chooseKey_eq_business_iff]
      simpa only [Fin.val_castSucc, Fin.val_last, ih] using
        (show ((∃ index : Fin time, decision index.val
          (AdaptiveQueries.history (policy decision) index.val sample) = some key) ∨
          (decision time (AdaptiveQueries.history (policy decision) time sample) = some key ∧
            ¬ (∃ index : Fin time, decision index.val
              (AdaptiveQueries.history (policy decision) index.val sample) = some key))) ↔
          (∃ index : Fin time, decision index.val
            (AdaptiveQueries.history (policy decision) index.val sample) = some key) ∨
          decision time (AdaptiveQueries.history (policy decision) time sample) = some key by tauto)

/-- The deterministic pool-freshness obligation reduces to a statement about
logical requests; all dummy coordinates are automatically outside the pool. -/
theorem business_pool_unread_iff (decision : Decision) (time : ℕ)
    (sample : AdaptiveQueries.Sample) (pool : Set ℕ) :
    AdaptiveQueries.poolUnread (businessKey '' pool)
      (AdaptiveQueries.history (policy decision) time sample) ↔
      ∀ index : Fin time, ∀ key ∈ pool, decision index.val
        (AdaptiveQueries.history (policy decision) index.val sample) ≠ some key := by
  constructor
  · intro hunread index key hkey hrequested
    have hhit := (cacheHit_iff_previously_requested decision time sample key).mpr ⟨index, hrequested⟩
    obtain ⟨position, hposition⟩ := hhit
    exact hunread position ⟨key, hkey, hposition.symm⟩
  · intro hrequests position hmem
    obtain ⟨key, hkey, heq⟩ := hmem
    have hhit : cacheHit (AdaptiveQueries.history (policy decision) time sample) (businessKey key) :=
      ⟨position, heq.symm⟩
    obtain ⟨index, hrequested⟩ := (cacheHit_iff_previously_requested decision time sample key).mp hhit
    exact hrequests index key hkey hrequested

theorem policy_history_keys_injective (decision : Decision) (time : ℕ)
    (sample : AdaptiveQueries.Sample) :
    Function.Injective (fun index : Fin time =>
      (AdaptiveQueries.history (policy decision) time sample index).1) := by
  induction time with
  | zero => intro index; exact Fin.elim0 index
  | succ time ih =>
      intro left right heq
      induction left using Fin.lastCases with
      | last =>
          induction right using Fin.lastCases with
          | last => rfl
          | cast right =>
              have hne := policy_fresh decision time sample right
              exact False.elim (hne (by
                simpa only [AdaptiveQueries.history_last, AdaptiveQueries.history_castSucc] using heq.symm))
      | cast left =>
          induction right using Fin.lastCases with
          | last =>
              have hne := policy_fresh decision time sample left
              exact False.elim (hne (by
                simpa only [AdaptiveQueries.history_last, AdaptiveQueries.history_castSucc] using heq))
          | cast right =>
              exact congrArg Fin.castSucc (ih (by
                simpa only [AdaptiveQueries.history_castSucc] using heq))

/-- Reference execution with direct business-key lookup, used only to state and
prove the semantics of the cached, always-fresh physical query implementation. -/
def directState {State : Type*} (initial : State) (command : State → Command)
    (step : State → Reply → State) (sample : AdaptiveQueries.Sample) : ℕ → State
  | 0 => initial
  | time + 1 =>
      let old := directState initial command step sample time
      step old (match command old with
        | none => none
        | some key => some (sample (businessKey key)))

theorem machineState_eq_directState {State : Type*} (initial : State) (command : State → Command)
    (step : State → Reply → State) (time : ℕ) (sample : AdaptiveQueries.Sample) :
    machineState initial command step time sample = directState initial command step sample time := by
  induction time with
  | zero => rfl
  | succ time ih =>
      cases hcommand : command (machineState initial command step time sample) with
      | none =>
          rw [machineState_done_step _ _ _ _ _ hcommand, ih]
          simp only [directState, ← ih, hcommand]
      | some key =>
          rw [machineState_query_step _ _ _ _ _ key hcommand, ih]
          simp only [directState, ← ih, hcommand]

theorem machineState_eq_of_business_agreement {State : Type*} (initial : State)
    (command : State → Command) (step : State → Reply → State) (time : ℕ)
    (sample other : AdaptiveQueries.Sample)
    (hagree : ∀ key, sample (businessKey key) = other (businessKey key)) :
    machineState initial command step time sample = machineState initial command step time other := by
  rw [machineState_eq_directState, machineState_eq_directState]
  induction time with
  | zero => rfl
  | succ time ih =>
      simp only [directState, ih]
      cases command (directState initial command step other time) with
      | none => rfl
      | some key => simp only [hagree]

theorem machineState_predictable {State : Type*} [MeasurableSpace State]
    (initial : State) (command : State → Command) (step : State → Reply → State)
    (hcommand : Measurable command) (hstep : Measurable (Function.uncurry step)) (time : ℕ) :
    Measurable[MeasurableSpace.comap
      (AdaptiveQueries.history (policy (stateDecision initial command step)) time)
      (inferInstance : MeasurableSpace (AdaptiveQueries.History time))]
        (machineState initial command step time) :=
  (measurable_foldState initial command step hcommand hstep time).comp
    (comap_measurable (AdaptiveQueries.history (policy (stateDecision initial command step)) time))

theorem machineState_indep_nextMark {State : Type*} [MeasurableSpace State]
    (initial : State) (command : State → Command) (step : State → Reply → State)
    (hcommand : Measurable command) (hstep : Measurable (Function.uncurry step)) (time : ℕ) :
    IndepFun (machineState initial command step time)
      (AdaptiveQueries.nextMark (policy (stateDecision initial command step)) time)
      AdaptiveQueries.sampleLaw :=
  (policy_history_indep_nextMark (stateDecision initial command step)
    (measurable_stateDecision initial command step hcommand hstep) time).comp
      (measurable_foldState initial command step hcommand hstep time) measurable_id

/-- If the transition treats `none` as completion, all later machine states are
constant while the physical query transcript is safely padded. -/
theorem machineState_stable_after_done {State : Type*} (initial : State)
    (command : State → Command) (step : State → Reply → State)
    (hstop : ∀ state, step state none = state) (time extra : ℕ)
    (sample : AdaptiveQueries.Sample)
    (hdone : command (machineState initial command step time sample) = none) :
    machineState initial command step (time + extra) sample =
      machineState initial command step time sample := by
  induction extra with
  | zero => simp
  | succ extra ih =>
      have hcurrent : command (machineState initial command step (time + extra) sample) = none := by
        rw [ih]
        exact hdone
      rw [Nat.add_succ, machineState_done_step _ _ _ _ _ hcurrent, hstop, ih]

end
end TailPacking.QueryMachine
