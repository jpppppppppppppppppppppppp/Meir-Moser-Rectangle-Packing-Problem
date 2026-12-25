import ProofFormalization.RuntimeReadiness
import ProofFormalization.RuntimeBookkeeping

/-! The current tile belongs to the selected row, and advance phases are safe. -/

namespace TailPacking.RuntimeGeometry

open PackingState Scheduling ConstructionRuntime

noncomputable section

def CutCurrent (runtime : ConstructionRuntime.State) : Prop :=
  runtime.phase = .prepareSplit ∨ runtime.phase = .split →
    ∀ row, runtime.row = some row → runtime.physical.cursor ∈ rowMembers row

def AdvanceReady (runtime : ConstructionRuntime.State) : Prop :=
  runtime.phase = .advance →
    PieceId.tile runtime.physical.cursor ∈ runtime.physical.geometry.active ∧
      runtime.physical.registry.DeadlinesChecked runtime.physical.cursor

theorem cutCurrent_of_other (runtime : ConstructionRuntime.State)
    (hp : runtime.phase ≠ .prepareSplit) (hs : runtime.phase ≠ .split) : CutCurrent runtime := by
  intro h
  exact False.elim (h.elim hp hs)

theorem initial_cutCurrent (m : ℕ) : CutCurrent (initial m) := by
  apply cutCurrent_of_other <;> simp [initial]

theorem initial_advanceReady (m : ℕ) : AdvanceReady (initial m) := by
  intro h
  simp [initial] at h

theorem chooseInherited_cutCurrent (runtime : ConstructionRuntime.State) (key : PieceId)
    (indices : Finset ℕ) (hassigned : (runtime.physical.registry.records key).assignment = some indices)
    (hcurrent : runtime.physical.cursor ∈ indices) : CutCurrent (chooseInherited runtime key) := by
  simp only [chooseInherited, hassigned]
  cases hcheck : CheckedRows.checkRow (runtime.physical.geometry.rectangles key).longSide
      (runtime.physical.geometry.rectangles key).shortSide indices with
  | none => apply cutCurrent_of_other <;> simp [fail]
  | some row =>
      intro _ other hother
      have heq : row = other := Option.some.inj hother
      rw [← heq]
      rw [(CheckedRows.checkRow_some_data _ _ indices row hcheck).2.2.2.2.2]
      exact hcurrent

theorem chooseMain_cutCurrent (m : ℕ) (runtime : ConstructionRuntime.State) : CutCurrent (chooseMain m runtime) := by
  unfold chooseMain
  dsimp only
  split
  · apply cutCurrent_of_other <;> simp [fail]
  · split <;> apply cutCurrent_of_other <;> simp [fail]

theorem selectRow_cutCurrent {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (records : Records m runtime)
    (hstarted : runtime.physical.registry.StartedAssigned)
    (hdeadlines : runtime.physical.registry.DeadlinesChecked runtime.physical.cursor) :
    CutCurrent (selectRow m runtime) := by
  unfold selectRow
  split
  · apply cutCurrent_of_other <;> simp
  · rename_i hunplaced
    cases hlabel : runtime.physical.labels runtime.physical.cursor with
    | unrevealed => apply cutCurrent_of_other <;> simp [fail]
    | main => exact chooseMain_cutCurrent m runtime
    | inherited key =>
        obtain ⟨_, _, _, _, assigned, hassigned, hcurrent, _⟩ :=
          Physical.State.unplaced_inherited_selects_waiting certificate.core records.sources records.canonical
            hstarted hdeadlines hunplaced key hlabel
        exact chooseInherited_cutCurrent runtime key assigned hassigned hcurrent

theorem finishHeight_cutCurrent {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (hm : 1 ≤ m)
    (hprimary : PieceId.primary ∈ runtime.physical.geometry.active)
    (chosen : MainChosen m a runtime) (mark : ℝ) : CutCurrent (finishHeight runtime mark) := by
  obtain ⟨hparent, batch, hselected, hnext, hbefore⟩ := chosen
  obtain ⟨row, hrow, hphase, _, ready⟩ := certificate.finishHeight_ready hm hparent hprimary batch hselected hnext hbefore mark
  have hp : (finishHeight runtime mark).parent = none := by
    unfold finishHeight
    dsimp only
    split <;> exact hparent
  intro _ other hother
  have heq : other = row := Option.some.inj (hother.symm.trans hrow)
  subst other
  apply ready.cursor_member
  intro key hkey
  rw [hp] at hkey
  cases hkey

theorem prepareSplit_cutCurrent {runtime : ConstructionRuntime.State}
    (hcurrent : ∀ row, runtime.row = some row → runtime.physical.cursor ∈ rowMembers row) :
    CutCurrent (prepareSplit runtime) := by
  unfold prepareSplit
  split
  · apply cutCurrent_of_other <;> simp [fail]
  · rename_i row hrow
    split
    · apply cutCurrent_of_other <;> simp [fail]
    · split
      · apply cutCurrent_of_other <;> simp [fail]
      · intro _ other hother
        exact hcurrent other hother

theorem step_cutCurrent {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (frame : GeometricFrame m runtime.physical)
    (hm : 1 ≤ m) (records : Records m runtime) (hstarted : runtime.physical.registry.StartedAssigned)
    (deadlines : DeadlineChecks runtime) (ready : Readiness m a runtime) (current : CutCurrent runtime)
    (horizon : ℕ) (reply : QueryMachine.Reply) : CutCurrent (step m horizon runtime reply) := by
  cases hphase : runtime.phase <;> simp only [step, hphase]
  case selectRow =>
    exact selectRow_cutCurrent certificate records hstarted
      (allDueAssigned_deadlinesChecked (deadlines.before_cut (Or.inl hphase)))
  case height => exact finishHeight_cutCurrent certificate hm frame.primary_active (ready.height hphase) _
  case prepareSplit => exact prepareSplit_cutCurrent (current (Or.inl hphase))
  case success => exact current
  case failure reason => exact current
  all_goals try simp only [finishQuotas, cacheBad, finishPermutation, checkLoads, checkAllocation,
    finishSplit, prepareQuota, fail]
  all_goals repeat' split
  all_goals apply cutCurrent_of_other <;> simp

theorem selectRow_advanceReady {m : ℕ} {runtime : ConstructionRuntime.State}
    (hdeadlines : runtime.physical.registry.DeadlinesChecked runtime.physical.cursor) :
    AdvanceReady (selectRow m runtime) := by
  unfold selectRow
  split
  · rename_i htile
    exact fun _ => ⟨htile, hdeadlines⟩
  · cases hlabel : runtime.physical.labels runtime.physical.cursor
    all_goals simp only [chooseMain, chooseInherited, fail]
    all_goals repeat' split
    all_goals intro h; simp at h

theorem Certificate.finish_advanceReady {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (hm : 1 ≤ m)
    (hN : AutomaticJobCreation.threshold ≤ runtime.physical.cursor)
    (hdeadlines : runtime.physical.registry.DeadlinesChecked runtime.physical.cursor)
    (row : RowOperation.PrescribedRow) (hrow : runtime.row = some row) (ready : RowReady m a runtime row)
    (hcurrent : runtime.physical.cursor ∈ rowMembers row) (mark : ℝ) : AdvanceReady (finishSplit runtime mark) := by
  have hcursor := ready.finish_cursor_and_tile hrow hcurrent mark
  have hdeadline := certificate.finish_deadlinesChecked hm hN hdeadlines row hrow ready mark
  intro _
  rw [hcursor.1]
  exact ⟨hcursor.2, hdeadline⟩

theorem step_advanceReady {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (hm : 1 ≤ m)
    (hN : AutomaticJobCreation.threshold ≤ runtime.physical.cursor)
    (deadlines : DeadlineChecks runtime) (ready : Readiness m a runtime)
    (current : CutCurrent runtime) (advance : AdvanceReady runtime)
    (horizon : ℕ) (reply : QueryMachine.Reply) : AdvanceReady (step m horizon runtime reply) := by
  cases hphase : runtime.phase <;> simp only [step, hphase]
  case selectRow =>
    exact selectRow_advanceReady
      (allDueAssigned_deadlinesChecked (deadlines.before_cut (Or.inl hphase)))
  case split =>
    obtain ⟨row, hrow, hready⟩ := ready.cut (Or.inr hphase)
    exact certificate.finish_advanceReady hm hN
      (allDueAssigned_deadlinesChecked (deadlines.before_cut (Or.inr (Or.inr (Or.inr hphase)))))
      row hrow hready (current (Or.inr hphase) row hrow) _
  case success => exact advance
  case failure reason => exact advance
  all_goals try simp only [finishQuotas, cacheBad, finishPermutation, checkLoads, checkAllocation,
    finishHeight, prepareSplit, prepareQuota, fail]
  all_goals repeat' split
  all_goals intro h; simp at h

end

end TailPacking.RuntimeGeometry
