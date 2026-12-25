import ProofFormalization.EndpointLedgerTransactions
import ProofFormalization.RuntimeEndpointData
import ProofFormalization.RuntimePrincipalExecution
import ProofFormalization.RuntimeReadiness

/-! Exact actual endpoint increments, including every deterministic bookkeeping phase. -/
namespace TailPacking.RuntimeEndpoints

open Set MeasureTheory ProbabilityTheory PackingState Scheduling ConstructionRuntime RuntimeGeometry

noncomputable section
set_option maxHeartbeats 1000000
attribute [local irreducible] Bins.binStart Bins.binLength

theorem ready_endpoint_bounds {origin : ℕ} {a : ℝ} {state : ConstructionRuntime.State}
    (core : state.physical.Core origin)
    (hN : AutomaticJobCreation.threshold ≤ state.physical.cursor)
    {row : RowOperation.PrescribedRow} (ready : RowReady origin a state row) :
    (1 / 8 : ℝ) * row.H ^ (5 / 4 : ℝ) ≤ row.endpoint ∧
      row.endpoint ≤ (1 + Geometry.eta) * row.H := by
  cases ready with
  | inherited key hparent hjob hactive indices hassigned hchecked =>
    rw [checked_assignment_eq core hN key hjob hactive indices hassigned row hchecked]
    exact ⟨RowPacking.ProcessedRow.endpoint_reserve _, RowPacking.ProcessedRow.endpoint_small _⟩
  | main hparent hprimary batch U hUlower hUupper hfit hbefore hagrees hnext =>
    rw [hagrees.height, hagrees.endpoint]
    have h := batch.marked_endpoint_bounds hUlower hUupper
    refine ⟨h.1.le, ?_⟩
    have hp := (batch.toPrescribedRow hUlower hUupper).height_pos
    have he : (batch.toPrescribedRow hUlower hUupper).endpoint <
        (batch.toPrescribedRow hUlower hUupper).H := h.2
    unfold Geometry.eta
    linarith

theorem finishSplit_endpointLoad {origin : ℕ} {a : ℝ} {state : ConstructionRuntime.State}
    (core : state.physical.Core origin)
    (hN : AutomaticJobCreation.threshold ≤ state.physical.cursor)
    (row : RowOperation.PrescribedRow) (hrow : state.row = some row)
    (ready : RowReady origin a state row) (mark : ℝ) (N : ℕ) :
    (finishSplit state mark).physical.registry.endpointLoad N = state.physical.registry.endpointLoad N +
      Endpoints.endpointLoad N row.H row.endpoint (splitMark mark) := by
  have hend := (ready_endpoint_bounds core hN ready).2
  have ht := splitMark_bounds mark
  cases ready with
  | inherited key hparent hjob hactive indices hassigned hchecked =>
    rw [finishSplit_inherited state row hrow key hparent mark]
    exact Registry.inherited_transaction_endpointLoad core.waiting key row
      (state.physical.geometry.rectangles key).x (state.physical.geometry.rectangles key).y
      (state.physical.geometry.rectangles key).longOrientation _ ht.1 ht.2 hend _ _
  | main hparent hprimary batch U hUlower hUupper hfit hbefore hagrees hnext =>
    have hf := hagrees.height.trans_le hfit
    rw [finishSplit_main state row hrow hparent hf mark]
    exact Registry.main_transaction_endpointLoad core.waiting row _ hf
      (state.physical.geometry.rectangles .primary).x (state.physical.geometry.rectangles .primary).y
      (state.physical.geometry.rectangles .primary).shortOrientation _ ht.1 ht.2 hend _ _

theorem nonSplit_cutHeight (origin horizon : ℕ) (state : ConstructionRuntime.State)
    (reply : QueryMachine.Reply) (hphase : state.phase ≠ .split) :
    (step origin horizon state reply).cutHeight = state.cutHeight := by
  cases hp : state.phase <;> simp only [step, hp]
  all_goals try simp only [finishQuotas, finishPermutation, cacheBad, checkLoads, checkAllocation,
    chooseMain, chooseInherited, selectRow, finishHeight, prepareSplit, prepareQuota, fail]
  all_goals repeat' split
  all_goals first | rfl | exact False.elim (hphase hp)

theorem step_endpointLoad {origin : ℕ} {a : ℝ} (horizon : ℕ) (state : ConstructionRuntime.State)
    (core : state.physical.Core origin)
    (hN : AutomaticJobCreation.threshold ≤ state.physical.cursor)
    (readiness : Readiness origin a state) (reply : QueryMachine.Reply) (N : ℕ) :
    (step origin horizon state reply).physical.registry.endpointLoad N = state.physical.registry.endpointLoad N +
      Endpoints.endpointLoad N (rowParameters state).1 (rowParameters state).2 (splitMark (reply.getD 0)) := by
  by_cases hphase : state.phase = .split
  · obtain ⟨row, hrow, ready⟩ := readiness.cut (Or.inr hphase)
    rw [rowParameters_split hphase hrow]
    simp only [step, hphase]
    exact finishSplit_endpointLoad core hN row hrow ready _ N
  · rw [rowParameters_other hphase]
    simp only [endpointLoad_zero_height, add_zero]
    exact Registry.endpointLoad_eq_of_persists (step_registry_persists origin horizon state reply)
      (PrincipalLedger.nonSplit_bookkeeping origin horizon state reply hphase).2 N

theorem step_cutHeight {origin : ℕ} {a : ℝ} (horizon : ℕ) (state : ConstructionRuntime.State)
    (readiness : Readiness origin a state) (reply : QueryMachine.Reply) :
    (step origin horizon state reply).cutHeight = state.cutHeight + (rowParameters state).1 := by
  by_cases hphase : state.phase = .split
  · obtain ⟨row, hrow, ready⟩ := readiness.cut (Or.inr hphase)
    rw [rowParameters_split hphase hrow]
    simp only [step, hphase]
    exact (ready.finish_values hrow _).2.1
  · rw [rowParameters_other hphase]
    simp only [add_zero]
    exact nonSplit_cutHeight origin horizon state reply hphase

end
end TailPacking.RuntimeEndpoints
