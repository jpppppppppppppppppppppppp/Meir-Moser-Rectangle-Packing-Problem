import ProofFormalization.EndpointExecutionHeight

/-! Exact program counters for cumulative cuts and all born endpoints. -/

namespace TailPacking.EndpointForest

open PackingState RowPacking

noncomputable section

theorem CutStep.boundary_increment {row : ProcessedRow} {theta : ℝ} {before after : EndpointHistory}
    (step : CutStep row theta before after) :
    after.totalSemiperimeter = before.totalSemiperimeter + (2 * row.H + row.endpoint) := by
  induction step with
  | start lower upper =>
      simp only [EndpointHistory.freshSplit, EndpointHistory.totalSemiperimeter]
      ring
  | left step ih => simp only [EndpointHistory.totalSemiperimeter, ih]; ring
  | right step ih => simp only [EndpointHistory.totalSemiperimeter, ih]; ring

theorem append_ordinary_counters (forest : Forest) (row : RowOperation.PrescribedRow) (theta : ℝ)
    (hreserve : (1 / 8 : ℝ) * row.H ^ (5 / 4 : ℝ) ≤ row.endpoint)
    (hendpoint : row.endpoint ≤ (1 + Geometry.eta) * row.H)
    (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ)) :
    let after := forest ++ [OrdinaryTree.create row.H row.endpoint theta row.height_pos hreserve hendpoint htLower htUpper]
    ordinaryHeight after = ordinaryHeight forest + row.H ∧
      cutSum after = cutSum forest + row.H ∧
      bornSemiperimeter after = bornSemiperimeter forest + (2 * row.H + row.endpoint) := by
  simp only [ordinaryHeight, cutSum, bornSemiperimeter, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, add_zero, OrdinaryTree.create,
    OrdinaryTree.cutSum, OrdinaryTree.bornSemiperimeter, EndpointHistory.cutHeightSum,
    EndpointHistory.totalSemiperimeter]
  constructor
  · trivial
  constructor
  · trivial
  · ring

theorem exists_process_at_address_counted (forest : Forest) (address : Address)
    (row : ProcessedRow) (theta : ℝ)
    (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ))
    (hwaiting : forestWaitingAt forest address = some (row.W, row.H)) :
    ∃ after : Forest, ForestStep forest after 0 row.H ∧
      bornSemiperimeter after = bornSemiperimeter forest + (2 * row.H + row.endpoint) ∧
      ∀ query : Address, forestWaitingAt after query =
        if query = address.child false then some (row.H, theta * row.endpoint)
        else if query = address.child true then some (row.H, (1 - theta) * row.endpoint)
        else if query = address then none else forestWaitingAt forest query := by
  induction forest generalizing address with
  | nil => simp [forestWaitingAt] at hwaiting
  | cons tree rest ih =>
      rcases address with ⟨root, branch, path⟩
      cases root with
      | zero =>
          cases branch with
          | false =>
              have step := EndpointHistory.processAt_cutStep tree.left path row theta htLower htUpper hwaiting
              let nextTree := tree.processLeft row theta (EndpointHistory.processAt tree.left path row theta) step
              refine ⟨nextTree :: rest, ForestStep.endpointLeft tree rest row theta _ step, ?_, ?_⟩
              · simp only [bornSemiperimeter, List.map_cons, List.sum_cons, nextTree,
                  OrdinaryTree.processLeft, OrdinaryTree.bornSemiperimeter, step.boundary_increment]
                ring
              intro query
              rcases query with ⟨queryRoot, queryBranch, queryPath⟩
              cases queryRoot with
              | zero =>
                  cases queryBranch with
                  | false =>
                      simpa [forestWaitingAt, nextTree, OrdinaryTree.processLeft, Address.child, Address.mk.injEq] using
                        EndpointHistory.waitingAt_processAt tree.left path row theta hwaiting queryPath
                  | true => simp [forestWaitingAt, nextTree, OrdinaryTree.processLeft, Address.child, Address.mk.injEq]
              | succ queryRoot => simp [forestWaitingAt, Address.child, Address.mk.injEq]
          | true =>
              have step := EndpointHistory.processAt_cutStep tree.right path row theta htLower htUpper hwaiting
              let nextTree := tree.processRight row theta (EndpointHistory.processAt tree.right path row theta) step
              refine ⟨nextTree :: rest, ForestStep.endpointRight tree rest row theta _ step, ?_, ?_⟩
              · simp only [bornSemiperimeter, List.map_cons, List.sum_cons, nextTree,
                  OrdinaryTree.processRight, OrdinaryTree.bornSemiperimeter, step.boundary_increment]
                ring
              intro query
              rcases query with ⟨queryRoot, queryBranch, queryPath⟩
              cases queryRoot with
              | zero =>
                  cases queryBranch with
                  | false => simp [forestWaitingAt, nextTree, OrdinaryTree.processRight, Address.child, Address.mk.injEq]
                  | true =>
                      simpa [forestWaitingAt, nextTree, OrdinaryTree.processRight, Address.child, Address.mk.injEq] using
                        EndpointHistory.waitingAt_processAt tree.right path row theta hwaiting queryPath
              | succ queryRoot => simp [forestWaitingAt, Address.child, Address.mk.injEq]
      | succ root =>
          obtain ⟨nextRest, step, hborn, hnext⟩ := ih ⟨root, branch, path⟩ hwaiting
          refine ⟨tree :: nextRest, ForestStep.later tree step, ?_, ?_⟩
          · simp only [bornSemiperimeter, List.map_cons, List.sum_cons] at hborn ⊢
            linarith
          intro query
          rcases query with ⟨queryRoot, queryBranch, queryPath⟩
          cases queryRoot with
          | zero => simp [forestWaitingAt, Address.child, Address.mk.injEq]
          | succ queryRoot =>
              simpa [forestWaitingAt, Address.child, Address.mk.injEq] using hnext ⟨queryRoot, queryBranch, queryPath⟩


theorem process_endpoint_counters {initial state : State} {forest : Forest}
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
      Nonempty (WaitingMap (endpointAfter state forbidden parentId row theta (by linarith) (by linarith)) afterForest) ∧ ordinaryHeight afterForest = ordinaryHeight forest ∧
      cutSum afterForest = cutSum forest + row.H ∧
      bornSemiperimeter afterForest = bornSemiperimeter forest + (2 * row.H + row.endpoint) := by
  let parent := state.rectangles (.endpoint parentId)
  let prescribed := RowOperation.PrescribedRow.ofProcessed row
  let after := endpointAfter state forbidden parentId row theta (by linarith) (by linarith)
  let base := RowOperation.childBase state forbidden (.endpoint parentId) prescribed parent.x parent.y parent.longOrientation
  have hwaiting : forestWaitingAt forest (mapping.address parentId) = some (row.W, row.H) := by
    rw [hwidth, hheight]
    exact mapping.lookup parentId hparent
  obtain ⟨afterForest, forestStep, hborn, hlookup⟩ := exists_process_at_address_counted forest
    (mapping.address parentId) row theta htLower htUpper hwaiting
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
  refine ⟨afterForest, .advance execution forestStep transaction, ⟨?_⟩, ?_, forestStep.account_increments.2, hborn⟩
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
