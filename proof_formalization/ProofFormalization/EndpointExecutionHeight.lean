import ProofFormalization.EndpointExecution

namespace TailPacking.EndpointForest

open PackingState RowPacking

noncomputable section

/-- The endpoint transaction also preserves the total ordinary-root height. -/
theorem process_endpoint_accounted_height {initial state : State} {forest : Forest}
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
      Nonempty (WaitingMap (endpointAfter state forbidden parentId row theta (by linarith) (by linarith)) afterForest) ∧ ordinaryHeight afterForest = ordinaryHeight forest := by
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
  refine ⟨afterForest, .advance execution forestStep transaction, ⟨?_⟩, ?_⟩
  rotate_left
  · simpa only [add_zero] using forestStep.account_increments.1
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

end

end TailPacking.EndpointForest
