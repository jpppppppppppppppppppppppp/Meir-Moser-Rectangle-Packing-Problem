import ProofFormalization.EndpointAddresses
import ProofFormalization.EndpointPlacementData

/-!
# Synchronizing actual endpoint transactions with their budget forest

Every live endpoint has a unique waiting-node address. Actual row-and-split
updates preserve this invariant and construct the matching forest step.
-/

namespace TailPacking.PackingState

noncomputable section

namespace RowOperation

theorem startAndSplit_endpoint_mem_iff (state : State) (forbidden : Finset PieceId) (parent : PieceId)
    (row : PrescribedRow) (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (id : ℕ) :
    PieceId.endpoint id ∈ (startAndSplit state forbidden parent row x y swapped theta ht₀ ht₁).active ↔
      (PieceId.endpoint id ∈ state.active ∧ PieceId.endpoint id ≠ parent) ∨
        id = childBase state forbidden parent row x y swapped ∨
        id = childBase state forbidden parent row x y swapped + 1 := by
  rw [startAndSplit_job_mem_iff _ _ _ _ _ _ _ _ _ _ _ (by trivial), newJobs, mem_rowNewJobs]
  simp only [reduceCtorEq, exists_false, false_or, PieceId.endpoint.injEq]
  rfl

end RowOperation

namespace MainRowOperation

theorem startAndSplit_endpoint_mem_iff (state : State) (forbidden : Finset PieceId)
    (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (id : ℕ) :
    PieceId.endpoint id ∈ (startAndSplit state forbidden row longSide hfit x y swapped theta ht₀ ht₁).active ↔
      PieceId.endpoint id ∈ state.active ∨
        id = childBase state forbidden row longSide hfit x y swapped ∨
        id = childBase state forbidden row longSide hfit x y swapped + 1 := by
  rw [startAndSplit_job_mem_iff _ _ _ _ _ _ _ _ _ _ _ _ (by trivial), newJobs, mem_rowNewJobs]
  simp only [reduceCtorEq, exists_false, false_or, PieceId.endpoint.injEq]
  rfl

end MainRowOperation

end

end TailPacking.PackingState

namespace TailPacking.EndpointForest

open PackingState RowPacking

noncomputable section

/-- Canonical coordinates are computed from the actual parent rectangle. -/
def endpointAfter (state : State) (forbidden : Finset PieceId) (parentId : ℕ)
    (row : ProcessedRow) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) : State :=
  let parent := state.rectangles (.endpoint parentId)
  RowOperation.startAndSplit state forbidden (.endpoint parentId) (.ofProcessed row)
    parent.x parent.y parent.longOrientation theta ht₀ ht₁

/-- The actual endpoint row locates its existing waiting node, performs its
real geometric transaction, and constructs a corresponding forest update.
No forest-step or total-budget assumption is needed. -/
theorem process_endpoint {initial state : State} {forest : Forest}
    (execution : AccountedExecution initial state forest) (mapping : WaitingMap state forest)
    (htracked : state.SourceTracked) (forbidden : Finset PieceId)
    (parentId : ℕ) (hparent : PieceId.endpoint parentId ∈ state.active)
    (row : ProcessedRow) (theta : ℝ)
    (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ))
    (hwidth : row.W = (state.rectangles (.endpoint parentId)).longSide)
    (hheight : row.H = (state.rectangles (.endpoint parentId)).shortSide)
    (hunused : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ state.active) :
    ∃ afterForest, AccountedExecution initial
      (endpointAfter state forbidden parentId row theta (by linarith) (by linarith)) afterForest ∧
      Nonempty (WaitingMap (endpointAfter state forbidden parentId row theta (by linarith) (by linarith)) afterForest) := by
  let parent := state.rectangles (.endpoint parentId)
  let prescribed := RowOperation.PrescribedRow.ofProcessed row
  let after := endpointAfter state forbidden parentId row theta (by linarith) (by linarith)
  let base := RowOperation.childBase state forbidden (.endpoint parentId) prescribed parent.x parent.y parent.longOrientation
  obtain ⟨afterForest, forestStep, hlookup⟩ := mapping.locate_processing_node parentId hparent row theta
    hwidth hheight htLower htUpper
  have hgeometry : parent.region = AffineBoxes.mapPoint parent.x parent.y parent.longOrientation ''
      RowPacking.rowSet prescribed.W prescribed.H := parent.inherited_parent_geometry prescribed hwidth hheight
  have hterminalFresh : PieceId.endpoint (state.freshEndpointAvoiding forbidden) ∉ state.active := by
    simpa only [Nat.add_zero] using (state.freshEndpointAvoiding_unused forbidden 0).1
  have hfresh := RowOperation.fresh_labels_of_endpoint_unused htracked (.endpoint parentId) prescribed
    (state.freshEndpointAvoiding forbidden) hterminalFresh hunused
  have event : EndpointAccountStep state
      (RowOperation.startAvoiding state forbidden (.endpoint parentId) prescribed parent.x parent.y parent.longOrientation) 0 0 :=
    .endpointRow state parentId hparent prescribed parent.x parent.y parent.longOrientation _ hfresh hgeometry
  have transaction : EndpointAccountTrace state after 0 row.H :=
    RowOperation.startAndSplit_trace state forbidden (.endpoint parentId) prescribed parent.x parent.y parent.longOrientation
      theta (by linarith) (by linarith) 0 event
  have hdims := RowOperation.startAndSplit_children_dimensions state forbidden (.endpoint parentId) prescribed
    parent.x parent.y parent.longOrientation theta htLower htUpper row.endpoint_small
  have hleft : PieceId.endpoint base ∉ state.active := by
    simpa only [Nat.add_zero] using
      (RowOperation.childBase_unused state forbidden (.endpoint parentId) prescribed parent.x parent.y parent.longOrientation 0).1
  have hright : PieceId.endpoint (base + 1) ∉ state.active :=
    (RowOperation.childBase_unused state forbidden (.endpoint parentId) prescribed parent.x parent.y parent.longOrientation 1).1
  refine ⟨afterForest, .advance execution forestStep transaction, ⟨?_⟩⟩
  apply mapping.processEndpoint after afterForest parentId base (base + 1) hparent row theta (by omega) hleft hright
  · intro id
    simpa only [ne_eq, PieceId.endpoint.injEq] using
      RowOperation.startAndSplit_endpoint_mem_iff state forbidden (.endpoint parentId) prescribed
        parent.x parent.y parent.longOrientation theta (by linarith) (by linarith) id
  · intro id hid hne
    exact RowOperation.startAndSplit_old_rectangle htracked forbidden (.endpoint parentId) prescribed
      parent.x parent.y parent.longOrientation theta (by linarith) (by linarith) hunused hid
      (fun heq => hne (PieceId.endpoint.inj heq))
  · exact hdims.1
  · exact hdims.2
  · exact hlookup

/-- A principal row uses the long side of its stored parent. -/
def principalAfter (state : State) (forbidden : Finset PieceId) (source : ℕ)
    (row : RowOperation.PrescribedRow) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) : State :=
  let parent := state.rectangles (.principal source)
  RowOperation.startAndSplit state forbidden (.principal source) row
    parent.x parent.y parent.longOrientation theta ht₀ ht₁

/-- A new ordinary root is derived from the actual principal transaction. -/
theorem process_principal {initial state : State} {forest : Forest}
    (execution : AccountedExecution initial state forest) (mapping : WaitingMap state forest)
    (htracked : state.SourceTracked) (forbidden : Finset PieceId)
    (source : ℕ) (hparent : PieceId.principal source ∈ state.active)
    (row : RowOperation.PrescribedRow) (theta : ℝ)
    (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ))
    (hwidth : row.W = (state.rectangles (.principal source)).longSide)
    (hheight : row.H = (state.rectangles (.principal source)).shortSide)
    (hreserve : (1 / 8 : ℝ) * row.H ^ (5 / 4 : ℝ) ≤ row.endpoint)
    (hendpoint : row.endpoint ≤ (1 + Geometry.eta) * row.H)
    (hunused : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ state.active) :
    let after := principalAfter state forbidden source row theta (by linarith) (by linarith)
    let afterForest := forest ++ [OrdinaryTree.create row.H row.endpoint theta row.height_pos hreserve hendpoint htLower htUpper]
    AccountedExecution initial after afterForest ∧ Nonempty (WaitingMap after afterForest) := by
  let parent := state.rectangles (.principal source)
  let after := principalAfter state forbidden source row theta (by linarith) (by linarith)
  let base := RowOperation.childBase state forbidden (.principal source) row parent.x parent.y parent.longOrientation
  have hgeometry := parent.inherited_parent_geometry row hwidth hheight
  have hterminalFresh : PieceId.endpoint (state.freshEndpointAvoiding forbidden) ∉ state.active := by
    simpa only [Nat.add_zero] using (state.freshEndpointAvoiding_unused forbidden 0).1
  have hfresh := RowOperation.fresh_labels_of_endpoint_unused htracked (.principal source) row
    (state.freshEndpointAvoiding forbidden) hterminalFresh hunused
  have event : EndpointAccountStep state
      (RowOperation.startAvoiding state forbidden (.principal source) row parent.x parent.y parent.longOrientation) row.H 0 :=
    .principalRow state source hparent row parent.x parent.y parent.longOrientation _ hfresh hgeometry hendpoint
  have transaction : EndpointAccountTrace state after row.H row.H :=
    RowOperation.startAndSplit_trace state forbidden (.principal source) row parent.x parent.y parent.longOrientation
      theta (by linarith) (by linarith) row.H event
  have hdims := RowOperation.startAndSplit_children_dimensions state forbidden (.principal source) row
    parent.x parent.y parent.longOrientation theta htLower htUpper hendpoint
  have hleft : PieceId.endpoint base ∉ state.active := by
    simpa only [Nat.add_zero] using
      (RowOperation.childBase_unused state forbidden (.principal source) row parent.x parent.y parent.longOrientation 0).1
  have hright : PieceId.endpoint (base + 1) ∉ state.active :=
    (RowOperation.childBase_unused state forbidden (.principal source) row parent.x parent.y parent.longOrientation 1).1
  refine ⟨execution.extend_ordinary_append row theta hreserve hendpoint htLower htUpper transaction, ⟨?_⟩⟩
  apply mapping.createOrdinary after row theta hreserve hendpoint htLower htUpper base (base + 1) (by omega) hleft hright
  · intro id
    simpa only [ne_eq, reduceCtorEq, not_false_eq_true, and_true] using
      RowOperation.startAndSplit_endpoint_mem_iff state forbidden (.principal source) row
        parent.x parent.y parent.longOrientation theta (by linarith) (by linarith) id
  · intro id hid
    exact RowOperation.startAndSplit_old_rectangle htracked forbidden (.principal source) row
      parent.x parent.y parent.longOrientation theta (by linarith) (by linarith) hunused hid (by simp)
  · exact hdims.1
  · exact hdims.2

/-- A main row spans the actual primary rectangle's short side. -/
def mainAfter (state : State) (forbidden : Finset PieceId)
    (row : RowOperation.PrescribedRow) (hfit : row.H ≤ (state.rectangles .primary).longSide)
    (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) : State :=
  let parent := state.rectangles .primary
  MainRowOperation.startAndSplit state forbidden row parent.longSide hfit
    parent.x parent.y parent.shortOrientation theta ht₀ ht₁

/-- The ordinary-root account and waiting-node addresses are established
for a real primary strip and its immediate endpoint split. -/
theorem process_main {initial state : State} {forest : Forest}
    (execution : AccountedExecution initial state forest) (mapping : WaitingMap state forest)
    (htracked : state.SourceTracked) (forbidden : Finset PieceId)
    (hparent : PieceId.primary ∈ state.active)
    (row : RowOperation.PrescribedRow) (hfit : row.H ≤ (state.rectangles .primary).longSide)
    (theta : ℝ) (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ))
    (hwidth : row.W = (state.rectangles .primary).shortSide)
    (hreserve : (1 / 8 : ℝ) * row.H ^ (5 / 4 : ℝ) ≤ row.endpoint)
    (hendpoint : row.endpoint ≤ (1 + Geometry.eta) * row.H)
    (hunused : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ state.active) :
    let after := mainAfter state forbidden row hfit theta (by linarith) (by linarith)
    let afterForest := forest ++ [OrdinaryTree.create row.H row.endpoint theta row.height_pos hreserve hendpoint htLower htUpper]
    AccountedExecution initial after afterForest ∧ Nonempty (WaitingMap after afterForest) := by
  let parent := state.rectangles .primary
  let after := mainAfter state forbidden row hfit theta (by linarith) (by linarith)
  let base := MainRowOperation.childBase state forbidden row parent.longSide hfit parent.x parent.y parent.shortOrientation
  have hgeometry := parent.primary_parent_geometry row hwidth
  have hterminalFresh : PieceId.endpoint (state.freshEndpointAvoiding forbidden) ∉ state.active := by
    simpa only [Nat.add_zero] using (state.freshEndpointAvoiding_unused forbidden 0).1
  have hfresh := RowOperation.fresh_labels_of_endpoint_unused htracked .primary row
    (state.freshEndpointAvoiding forbidden) hterminalFresh hunused
  have event : EndpointAccountStep state
      (MainRowOperation.startAvoiding state forbidden row parent.longSide hfit parent.x parent.y parent.shortOrientation) row.H 0 :=
    .mainRow state hparent row parent.longSide hfit parent.x parent.y parent.shortOrientation _ hfresh hgeometry hendpoint
  have transaction : EndpointAccountTrace state after row.H row.H :=
    MainRowOperation.startAndSplit_trace state forbidden row parent.longSide hfit parent.x parent.y parent.shortOrientation
      theta (by linarith) (by linarith) event
  have hdims := MainRowOperation.startAndSplit_children_dimensions state forbidden row parent.longSide hfit
    parent.x parent.y parent.shortOrientation theta htLower htUpper hendpoint
  have hleft : PieceId.endpoint base ∉ state.active := by
    simpa only [Nat.add_zero] using
      (MainRowOperation.childBase_unused state forbidden row parent.longSide hfit parent.x parent.y parent.shortOrientation 0).1
  have hright : PieceId.endpoint (base + 1) ∉ state.active :=
    (MainRowOperation.childBase_unused state forbidden row parent.longSide hfit parent.x parent.y parent.shortOrientation 1).1
  refine ⟨execution.extend_ordinary_append row theta hreserve hendpoint htLower htUpper transaction, ⟨?_⟩⟩
  apply mapping.createOrdinary after row theta hreserve hendpoint htLower htUpper base (base + 1) (by omega) hleft hright
  · intro id
    exact MainRowOperation.startAndSplit_endpoint_mem_iff state forbidden row parent.longSide hfit
      parent.x parent.y parent.shortOrientation theta (by linarith) (by linarith) id
  · intro id hid
    exact MainRowOperation.startAndSplit_old_rectangle htracked forbidden row parent.longSide hfit
      parent.x parent.y parent.shortOrientation theta (by linarith) (by linarith) hunused hid (by simp)
  · exact hdims.1
  · exact hdims.2

end

end TailPacking.EndpointForest
