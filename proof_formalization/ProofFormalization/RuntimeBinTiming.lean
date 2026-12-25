import ProofFormalization.RuntimeFreshness

/-! Actual quota and permutation requests occur only after whole-bin
revelation is due; the pending pool is the current registered input pool. -/

namespace TailPacking.ConstructionRuntime

open Set PackingState Scheduling

noncomputable section

def BinWork (m : ℕ) (state : State) : Prop :=
  state.phase = .quota ∨ state.phase = .permutation →
    CausalBounds.revealTime (Bins.binStart m state.currentBin) ≤ state.physical.cursor ∧
      state.poolRegistry = state.physical.registry ∧
      ∀ key ∈ state.quotaQueue, key ∈ BinRevelation.pool state.poolRegistry m state.currentBin

theorem binWork_of_positive_rank (m : ℕ) (state : State) (h : 0 < phaseRank state.phase) : BinWork m state := by
  rintro (hphase | hphase) <;> simp [hphase, phaseRank] at h

theorem prepareQuota_binWork {m : ℕ} (hm : 1 ≤ m) (state : State) (bin : ℕ)
    (hdue : bin ∈ RevealSchedule.dueBins m state.physical.cursor) : BinWork m (prepareQuota m state bin) := by
  intro _
  refine ⟨(RevealSchedule.mem_dueBins hm).mp hdue, rfl, ?_⟩
  intro key hkey
  simpa only [prepareQuota, Finset.mem_toList] using hkey

theorem finishQuotas_binWork {m : ℕ} {state : State} (h : BinWork m state)
    (hphase : state.phase = .quota) : BinWork m (finishQuotas m state) := by
  unfold finishQuotas
  split
  · intro hnew
    simp [cacheBad] at hnew
  · split
    · intro _
      exact h (Or.inl hphase)
    · intro hnew
      simp [cacheBad] at hnew

theorem finishPermutation_binWork (m : ℕ) (state : State) (mark : ℝ) :
    BinWork m (finishPermutation m state mark) := by
  unfold finishPermutation
  split <;> intro hnew <;> simp [cacheBad] at hnew

theorem step_binWork {m : ℕ} (hm : 1 ≤ m) (horizon : ℕ) (state : State) (reply : QueryMachine.Reply)
    (h : BinWork m state) : BinWork m (step m horizon state reply) := by
  cases hphase : state.phase <;> simp only [step, hphase]
  · split <;> intro hnew <;> simp at hnew
  · cases hnext : RevealSchedule.nextDue m state.physical.cursor state.cached with
    | none =>
      intro hnew
      simp at hnew
    | some bin => exact prepareQuota_binWork hm state bin (RevealSchedule.nextDue_some_spec hnext).1
  · cases hqueue : state.quotaQueue with
    | nil => exact finishQuotas_binWork h hphase
    | cons key rest =>
      intro _
      have hold := h (Or.inl hphase)
      refine ⟨hold.1, hold.2.1, ?_⟩
      intro other hother
      apply hold.2.2
      rw [hqueue]
      exact List.mem_cons_of_mem key hother
  · exact finishPermutation_binWork m state _
  · exact binWork_of_positive_rank m _ (lt_of_lt_of_le (by norm_num) (checkLoads_rank state))
  · cases hqueue : state.allocationQueue with
    | nil =>
      apply binWork_of_positive_rank
      norm_num [phaseRank]
    | cons key rest =>
      have hrank := checkAllocation_rank m { state with allocationQueue := rest } key
      have hrank' : 2 ≤ phaseRank (checkAllocation m { state with allocationQueue := rest } key).phase := by
        simpa only [hphase, phaseRank] using hrank
      simpa only [hphase] using binWork_of_positive_rank m
        (checkAllocation m { state with allocationQueue := rest } key)
        (lt_of_lt_of_le (by norm_num : 0 < 2) hrank')
  · exact binWork_of_positive_rank m _ (lt_of_lt_of_le (by norm_num) (selectRow_rank m state))
  · exact binWork_of_positive_rank m _ (lt_of_lt_of_le (by norm_num) (finishHeight_rank state _))
  · exact binWork_of_positive_rank m _ (lt_of_lt_of_le (by norm_num) (prepareSplit_rank state))
  · exact binWork_of_positive_rank m _ (lt_of_lt_of_le (by norm_num) (finishSplit_rank state _))
  · split <;> intro hnew <;> simp [fail] at hnew
  · exact h
  · exact h

theorem run_binWork {m : ℕ} (hm : 1 ≤ m) (horizon time : ℕ) (sample : AdaptiveQueries.Sample) :
    BinWork m (run m horizon time sample) := by
  induction time with
  | zero =>
    intro hnew
    simp [run_zero, initial] at hnew
  | succ time ih =>
    unfold run
    rw [QueryMachine.machineState_succ]
    exact step_binWork hm horizon _ _ ih

def quotaRelease (m : ℕ) (job : JobRecord) : ℕ :=
  if h : (Bins.completeBins m job.height).Nonempty then
    CausalBounds.revealTime (Bins.binStart m ((Bins.completeBins m job.height).min' h)) else 0

theorem quotaRelease_le_of_complete {m b : ℕ} (hm : 1 ≤ m) (job : JobRecord)
    (hb : b ∈ Bins.completeBins m job.height) :
    quotaRelease m job ≤ CausalBounds.revealTime (Bins.binStart m b) := by
  rw [quotaRelease, dif_pos ⟨b, hb⟩]
  apply RevealSchedule.revealTime_mono
  apply (Bins.binStart_strictMono m hm).monotone
  exact Finset.min'_le _ _ hb

theorem command_quota {state : State} {key : PieceId}
    (hcommand : command state = some (RuntimeKeys.quota key)) :
    state.phase = .quota ∧ state.quotaQueue.head? = some key := by
  cases hphase : state.phase <;>
    simp only [command, hphase, Option.some.injEq, reduceCtorEq] at hcommand
  · cases hhead : state.quotaQueue.head? with
    | none => simp [hhead] at hcommand
    | some other =>
      have heq : RuntimeKeys.quota other = RuntimeKeys.quota key := by simpa [hhead] using hcommand
      have heq' := RuntimeKeys.quota_injective heq
      exact ⟨rfl, congrArg some heq'⟩
  · exact False.elim (RuntimeKeys.quota_ne_permutation _ _ hcommand.symm)
  · exact False.elim (RuntimeKeys.quota_ne_mainHeight _ _ hcommand.symm)
  · exact False.elim (RuntimeKeys.quota_ne_endpointSplit _ _ hcommand.symm)

theorem command_permutation {state : State} {bin : ℕ}
    (hcommand : command state = some (RuntimeKeys.permutation bin)) :
    state.phase = .permutation ∧ state.currentBin = bin := by
  cases hphase : state.phase <;>
    simp only [command, hphase, Option.some.injEq, reduceCtorEq] at hcommand
  · cases hhead : state.quotaQueue.head? with
    | none => simp [hhead] at hcommand
    | some key =>
      have heq : RuntimeKeys.quota key = RuntimeKeys.permutation bin := by simpa [hhead] using hcommand
      exact False.elim (RuntimeKeys.quota_ne_permutation _ _ heq)
  · exact ⟨rfl, RuntimeKeys.permutation_injective hcommand⟩
  · exact False.elim (RuntimeKeys.permutation_ne_mainHeight _ _ hcommand.symm)
  · exact False.elim (RuntimeKeys.permutation_ne_endpointSplit _ _ hcommand.symm)

theorem run_permutation_request_due {m horizon time : ℕ} (hm : 1 ≤ m) (sample : AdaptiveQueries.Sample)
    (bin : ℕ) (hcommand : command (run m horizon time sample) = some (RuntimeKeys.permutation bin)) :
    CausalBounds.revealTime (Bins.binStart m bin) ≤ (run m horizon time sample).physical.cursor := by
  have hc := command_permutation hcommand
  have hwork := run_binWork hm horizon time sample (Or.inr hc.1)
  rw [hc.2] at hwork
  exact hwork.1

theorem run_quota_request_due {m horizon time : ℕ} (hm : 1 ≤ m) (sample : AdaptiveQueries.Sample)
    (key : PieceId) (hcommand : command (run m horizon time sample) = some (RuntimeKeys.quota key)) :
    key ∈ (run m horizon time sample).physical.registry.registered ∧
      quotaRelease m ((run m horizon time sample).physical.registry.records key) ≤
        (run m horizon time sample).physical.cursor := by
  have hc := command_quota hcommand
  have hwork := run_binWork hm horizon time sample (Or.inl hc.1)
  have hkey : key ∈ (run m horizon time sample).quotaQueue :=
    List.mem_of_mem_head? (by rw [hc.2]; simp)
  have hpool := hwork.2.2 key hkey
  rw [hwork.2.1] at hpool
  have hp := Finset.mem_filter.mp hpool
  exact ⟨hp.1, (quotaRelease_le_of_complete hm _ hp.2).trans hwork.1⟩

end

end TailPacking.ConstructionRuntime
