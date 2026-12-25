import ProofFormalization.PhysicalBudgetTrace
import ProofFormalization.AssignmentCommit

namespace TailPacking.PhysicalBudgets

open PackingState Scheduling

noncomputable section

theorem retired_assign (registry : Registry) (key : PieceId) (indices : Finset ℕ) :
    RetiredPreserved registry (registry.assign key indices) := by
  intro other hother hstarted
  refine ⟨hother, ?_⟩
  rw [Registry.assign_started]
  exact hstarted

/-- Recording an actual allocation preserves both the accounting trace and
all retired-source flags. Core validity is checked by commitAssignment_core. -/
theorem Trace.commitAssignment {m : ℕ} {a : ℝ} {state : Physical.State} {data : Data}
    (trace : Trace m a state data) (key : PieceId) (indices : Finset ℕ) :
    Trace m a (state.commitAssignment key indices) data :=
  .bookkeeping trace _ rfl (retired_assign state.registry key indices)

theorem Trace.relabel {m : ℕ} {a : ℝ} {state : Physical.State} {data : Data}
    (trace : Trace m a state data) (labels : ℕ → IndexLabel) :
    Trace m a { state with labels := labels } data :=
  .bookkeeping trace _ rfl (fun _ hkey hstarted => ⟨hkey, hstarted⟩)

end

end TailPacking.PhysicalBudgets
