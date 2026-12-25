import ProofFormalization.RuntimeBinTiming

/-! The real quota queue uses one cached random coordinate per job, shared
across every bin to which the job contributes. -/

namespace TailPacking.ConstructionRuntime

open PackingState Scheduling

noncomputable section

def sampleQuotaMark (sample : AdaptiveQueries.Sample) (key : PieceId) : ℝ :=
  unitMark (sample (QueryMachine.businessKey (RuntimeKeys.quota key)))

def QuotaData (m : ℕ) (values : PieceId → ℝ) (runtime : State) : Prop :=
  ((runtime.phase = .quota ∨ runtime.phase = .permutation) →
    runtime.quotaQueue.Nodup ∧ ∀ key ∈ BinRevelation.pool runtime.poolRegistry m runtime.currentBin,
      key ∉ runtime.quotaQueue → runtime.quotaMarks key = values key) ∧
    (runtime.phase = .permutation → runtime.quotaQueue = [])

theorem quotaData_of_positive_rank (m : ℕ) (values : PieceId → ℝ) (runtime : State)
    (hrank : 0 < phaseRank runtime.phase) : QuotaData m values runtime := by
  constructor
  · rintro (hp | hp) <;> simp [hp, phaseRank] at hrank
  · intro hp
    simp [hp, phaseRank] at hrank

theorem initial_quotaData (m : ℕ) (values : PieceId → ℝ) : QuotaData m values (initial m) := by
  simp [QuotaData, initial]

theorem prepareQuota_quotaData (m : ℕ) (values : PieceId → ℝ) (runtime : State) (bin : ℕ) :
    QuotaData m values (prepareQuota m runtime bin) := by
  refine ⟨fun _ => ⟨Finset.nodup_toList _, ?_⟩, ?_⟩
  · intro key hkey hnot
    exact (hnot (Finset.mem_toList.mpr hkey)).elim
  · simp [prepareQuota]

theorem finishQuotas_quotaData {m : ℕ} {values : PieceId → ℝ} {runtime : State}
    (h : QuotaData m values runtime) (hphase : runtime.phase = .quota)
    (hempty : runtime.quotaQueue = []) : QuotaData m values (finishQuotas m runtime) := by
  unfold finishQuotas
  split
  · simp [QuotaData, cacheBad]
  · split
    · exact ⟨fun _ => h.1 (Or.inl hphase), fun _ => hempty⟩
    · simp [QuotaData, cacheBad]

theorem finishPermutation_quotaData (m : ℕ) (values : PieceId → ℝ) (runtime : State) (mark : ℝ) :
    QuotaData m values (finishPermutation m runtime mark) := by
  unfold finishPermutation
  split <;> simp [QuotaData, cacheBad]

theorem step_quotaData (m horizon : ℕ) (values : PieceId → ℝ) (runtime : State)
    (reply : QueryMachine.Reply) (h : QuotaData m values runtime)
    (hreply : ∀ key, command runtime = some (RuntimeKeys.quota key) →
      unitMark (reply.getD 0) = values key) :
    QuotaData m values (step m horizon runtime reply) := by
  classical
  cases hphase : runtime.phase <;> simp only [step, hphase]
  · split <;> simp [QuotaData]
  · cases hnext : RevealSchedule.nextDue m runtime.physical.cursor runtime.cached with
    | none => simp [QuotaData]
    | some bin => exact prepareQuota_quotaData m values runtime bin
  · cases hqueue : runtime.quotaQueue with
    | nil => exact finishQuotas_quotaData h hphase hqueue
    | cons key rest =>
      simp only
      have hold := h.1 (Or.inl hphase)
      have hnodup : (key :: rest).Nodup := hqueue ▸ hold.1
      have hvalue := hreply key (by simp [command, hphase, hqueue])
      refine ⟨fun _ => ⟨(List.nodup_cons.mp hnodup).2, ?_⟩, ?_⟩
      · intro other hother hnot
        by_cases heq : other = key
        · subst other
          simpa only [Function.update_self] using hvalue
        · change Function.update runtime.quotaMarks key (unitMark (reply.getD 0)) other = values other
          rw [Function.update_of_ne heq]
          exact hold.2 other hother (by rw [hqueue]; simp [heq, hnot])
      · simp
  · exact finishPermutation_quotaData m values runtime _
  · exact quotaData_of_positive_rank m values _ (lt_of_lt_of_le (by norm_num) (checkLoads_rank runtime))
  · cases hqueue : runtime.allocationQueue with
    | nil => apply quotaData_of_positive_rank; norm_num [phaseRank]
    | cons key rest =>
      have hrank := checkAllocation_rank m { runtime with allocationQueue := rest } key
      have hrank' : 2 ≤ phaseRank (checkAllocation m { runtime with allocationQueue := rest } key).phase := by
        simpa only [hphase, phaseRank] using hrank
      simpa only [hphase] using quotaData_of_positive_rank m values
        (checkAllocation m { runtime with allocationQueue := rest } key)
        (lt_of_lt_of_le (by norm_num : 0 < 2) hrank')
  · exact quotaData_of_positive_rank m values _ (lt_of_lt_of_le (by norm_num) (selectRow_rank m runtime))
  · exact quotaData_of_positive_rank m values _ (lt_of_lt_of_le (by norm_num) (finishHeight_rank runtime _))
  · exact quotaData_of_positive_rank m values _ (lt_of_lt_of_le (by norm_num) (prepareSplit_rank runtime))
  · exact quotaData_of_positive_rank m values _ (lt_of_lt_of_le (by norm_num) (finishSplit_rank runtime _))
  · split <;> simp [QuotaData, fail]
  · exact h
  · exact h

theorem run_quotaData (m horizon time : ℕ) (sample : AdaptiveQueries.Sample) :
    QuotaData m (sampleQuotaMark sample) (run m horizon time sample) := by
  induction time with
  | zero => exact initial_quotaData m _
  | succ time ih =>
    unfold run
    rw [QueryMachine.machineState_succ]
    apply step_quotaData m horizon _ _ _ ih
    intro key hcommand
    have hreply := QueryMachine.actualReply_query
      (QueryMachine.stateDecision (initial m) command (step m horizon)) time sample
      (RuntimeKeys.quota key) hcommand
    rw [hreply]
    rfl

theorem run_quotaMarks_complete {m horizon time : ℕ} {sample : AdaptiveQueries.Sample}
    (hphase : (run m horizon time sample).phase = .permutation ∨
      ((run m horizon time sample).phase = .quota ∧ (run m horizon time sample).quotaQueue = [])) :
    ∀ key ∈ BinRevelation.pool (run m horizon time sample).poolRegistry m
      (run m horizon time sample).currentBin,
      (run m horizon time sample).quotaMarks key = sampleQuotaMark sample key := by
  have h := run_quotaData m horizon time sample
  rcases hphase with hp | ⟨hp, hempty⟩
  · intro key hkey
    exact (h.1 (Or.inr hp)).2 key hkey (by rw [h.2 hp]; simp)
  · intro key hkey
    exact (h.1 (Or.inl hp)).2 key hkey (by rw [hempty]; simp)

theorem sampleQuotaMark_mem (sample : AdaptiveQueries.Sample) (key : PieceId) :
    sampleQuotaMark sample key ∈ Set.Ico (0 : ℝ) 1 := unitMark_mem _

end

end TailPacking.ConstructionRuntime
