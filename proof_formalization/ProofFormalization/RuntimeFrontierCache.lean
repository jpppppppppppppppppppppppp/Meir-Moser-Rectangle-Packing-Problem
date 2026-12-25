import ProofFormalization.RuntimeCurrent

/-! Cache protection of the next main position, including the empty initial state. -/

namespace TailPacking.RuntimeGeometry

open PackingState Scheduling ConstructionRuntime

noncomputable section

def ChosenCache (m : ℕ) (runtime : ConstructionRuntime.State) : Prop :=
  (runtime.phase = .height ∨ runtime.phase = .prepareSplit ∨ runtime.phase = .split) →
    runtime.parent = none → ∀ i, runtime.physical.cursor ≤ i → i ≤ runtime.selectedNext →
      i ∈ LabelLedger.cachedPositions m runtime.cached

def InitialOrCachedFrontier (m : ℕ) (runtime : ConstructionRuntime.State) : Prop :=
  (runtime.physical.registry.registered = ∅ ∧ runtime.physical.nextMain = m) ∨
    ∀ i, m ≤ i → i ≤ runtime.physical.nextMain → i ∈ LabelLedger.cachedPositions m runtime.cached

theorem initial_chosenCache (m : ℕ) : ChosenCache m (initial m) := by
  intro h
  simp [initial] at h

theorem initial_frontierCache (m : ℕ) : InitialOrCachedFrontier m (initial m) :=
  Or.inl ⟨rfl, rfl⟩

theorem chosenCache_of_other (m : ℕ) (runtime : ConstructionRuntime.State)
    (hh : runtime.phase ≠ .height) (hp : runtime.phase ≠ .prepareSplit)
    (hs : runtime.phase ≠ .split) : ChosenCache m runtime := by
  intro h
  exact False.elim (h.elim hh (fun h => h.elim hp hs))

theorem batch_interval_cached {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (batch : MainRows.MainRowBatch {i | runtime.physical.labels i = .main} m runtime.physical.cursor a
      (runtime.physical.geometry.rectangles .primary).shortSide)
    (hbins : requiredBinFailure runtime {batch.bin, batch.bin + 1} = none)
    {i : ℕ} (hlo : runtime.physical.cursor ≤ i) (hhi : i ≤ batch.indices batch.selection.count) :
    i ∈ LabelLedger.cachedPositions m runtime.cached := by
  have hcached := (requiredBinFailure_none_iff runtime _).mp hbins
  have hnext := (MainRows.mem_mainCandidates _ _ _ _).mp batch.selection.next_in_candidates
  have hstart : Bins.binStart m batch.bin ≤ i := batch.bin_start.trans hlo
  have hend : i < Bins.binStart m (batch.bin + 2) := hhi.trans_lt hnext.2.1
  by_cases hfirst : i < Bins.binStart m (batch.bin + 1)
  · exact LabelLedger.mem_cachedPositions.mpr ⟨batch.bin, (hcached batch.bin (by simp)).1,
      Finset.mem_Ico.mpr ⟨hstart, hfirst⟩⟩
  · exact LabelLedger.mem_cachedPositions.mpr ⟨batch.bin + 1, (hcached (batch.bin + 1) (by simp)).1,
      Finset.mem_Ico.mpr ⟨by omega, by simpa only [Nat.add_assoc] using hend⟩⟩

theorem chooseMain_chosenCache {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (hm : 1 ≤ m)
    (batch : MainRows.MainRowBatch {i | runtime.physical.labels i = .main} m runtime.physical.cursor a
      (runtime.physical.geometry.rectangles .primary).shortSide) : ChosenCache m (chooseMain m runtime) := by
  cases hbins : requiredBinFailure runtime {batch.bin, batch.bin + 1} with
  | none =>
      rw [(certificate.chooseMain_selection hm batch hbins).1]
      intro _ _ i hlo hhi
      exact batch_interval_cached batch hbins hlo hhi
  | some reason =>
      have hbin := MainSelectionMeasurability.containingBin_unique hm batch.bin_start batch.bin_end
      have heq : chooseMain m runtime = fail runtime reason := by simp only [chooseMain, hbin, hbins]
      rw [heq]
      apply chosenCache_of_other <;> simp [fail]

theorem chooseInherited_chosenCache (m : ℕ) (runtime : ConstructionRuntime.State) (key : PieceId) :
    ChosenCache m (chooseInherited runtime key) := by
  unfold chooseInherited
  split
  · apply chosenCache_of_other <;> simp [fail]
  · dsimp only
    split
    · apply chosenCache_of_other <;> simp [fail]
    · intro _ hp
      cases hp

theorem step_chosenCache {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (hm : 1 ≤ m) (cache : ChosenCache m runtime)
    (hbatch : runtime.physical.labels runtime.physical.cursor = .main →
      Nonempty (MainRows.MainRowBatch {i | runtime.physical.labels i = .main} m runtime.physical.cursor a
        (runtime.physical.geometry.rectangles .primary).shortSide))
    (horizon : ℕ) (reply : QueryMachine.Reply) : ChosenCache m (step m horizon runtime reply) := by
  cases hphase : runtime.phase <;> simp only [step, hphase]
  case selectRow =>
    unfold selectRow
    split
    · apply chosenCache_of_other <;> simp
    · cases hlabel : runtime.physical.labels runtime.physical.cursor with
      | unrevealed => apply chosenCache_of_other <;> simp [fail]
      | main =>
          obtain ⟨batch⟩ := hbatch hlabel
          exact chooseMain_chosenCache certificate hm batch
      | inherited key => exact chooseInherited_chosenCache m runtime key
  case height =>
    unfold finishHeight
    dsimp only
    split
    · apply chosenCache_of_other <;> simp [fail]
    · exact fun _ => cache (Or.inl hphase)
  case prepareSplit =>
    unfold prepareSplit
    split
    · apply chosenCache_of_other <;> simp [fail]
    · split
      · apply chosenCache_of_other <;> simp [fail]
      · split
        · apply chosenCache_of_other <;> simp [fail]
        · exact fun _ => cache (Or.inr (Or.inl hphase))
  case success => exact cache
  case failure reason => exact cache
  all_goals try simp only [finishQuotas, cacheBad, finishPermutation, checkLoads, checkAllocation,
    finishSplit, prepareQuota, fail]
  all_goals repeat' split
  all_goals apply chosenCache_of_other <;> simp

theorem nonSplit_registered_next (m horizon : ℕ) (runtime : ConstructionRuntime.State) (reply : QueryMachine.Reply)
    (hnot : runtime.phase ≠ .split) :
    (step m horizon runtime reply).physical.registry.registered = runtime.physical.registry.registered ∧
      (step m horizon runtime reply).physical.nextMain = runtime.physical.nextMain := by
  cases hphase : runtime.phase <;> simp only [step, hphase]
  case split => exact False.elim (hnot hphase)
  all_goals try simp only [finishQuotas, cacheBad, finishPermutation, checkLoads, checkAllocation,
    chooseMain, chooseInherited, selectRow, finishHeight, prepareSplit, prepareQuota, fail]
  all_goals repeat' ((try dsimp only); split)
  all_goals simp [Physical.State.commitLabels, Physical.State.commitAssignment, Registry.assign, Physical.State.advance]

theorem nonSplit_frontierCache {m : ℕ} {runtime : ConstructionRuntime.State}
    (cache : InitialOrCachedFrontier m runtime) (hnot : runtime.phase ≠ .split)
    (horizon : ℕ) (reply : QueryMachine.Reply) : InitialOrCachedFrontier m (step m horizon runtime reply) := by
  have hmeta := nonSplit_registered_next m horizon runtime reply hnot
  have hcached := ConstructionRuntime.step_cached_mono m horizon runtime reply
  rcases cache with ⟨hempty, hnext⟩ | hprefix
  · exact Or.inl ⟨hmeta.1.trans hempty, hmeta.2.trans hnext⟩
  · apply Or.inr
    intro i hi hnext
    rw [hmeta.2] at hnext
    exact LabelLedger.cachedPositions_mono hcached (hprefix i hi hnext)

theorem Certificate.finish_frontierCache {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (frame : GeometricFrame m runtime.physical)
    (cache : InitialOrCachedFrontier m runtime) (chosen : ChosenCache m runtime)
    (hphase : runtime.phase = .split)
    (row : RowOperation.PrescribedRow) (hrow : runtime.row = some row)
    (ready : RowReady m a runtime row) (mark : ℝ) : InitialOrCachedFrontier m (finishSplit runtime mark) := by
  have ht := splitMark_bounds mark
  cases ready with
  | inherited key hparent hjob hactive indices hassigned hchecked =>
      have hregistered := ((certificate.core.waiting key hjob).1.mp hactive).1
      have hprefix : ∀ i, m ≤ i → i ≤ runtime.physical.nextMain → i ∈ LabelLedger.cachedPositions m runtime.cached := by
        rcases cache with ⟨hempty, _⟩ | hprefix
        · rw [hempty] at hregistered
          cases hregistered
        · exact hprefix
      rw [finishSplit_inherited runtime row hrow key hparent mark]
      exact Or.inr hprefix
  | main hparent hprimary batch U hUlower hUupper hfit hbefore hagrees hnext =>
      have hcursor := main_batch_cursor_eq_next certificate.core frame.frontier batch hbefore
      have hselected := chosen (Or.inr (Or.inr hphase)) hparent
      have hprefix : ∀ i, m ≤ i → i ≤ runtime.selectedNext → i ∈ LabelLedger.cachedPositions m runtime.cached := by
        intro i hi hupper
        by_cases hfuture : runtime.physical.cursor ≤ i
        · exact hselected i hfuture hupper
        · rcases cache with ⟨_, hfirst⟩ | hold
          · have hcur : runtime.physical.cursor = m := hcursor.trans hfirst
            omega
          · exact hold i hi (by omega)
      rw [finishSplit_main runtime row hrow hparent (hagrees.height.trans_le hfit) mark]
      exact Or.inr hprefix

end

end TailPacking.RuntimeGeometry
