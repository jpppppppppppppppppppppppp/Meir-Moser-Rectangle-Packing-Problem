import ProofFormalization.RowTransactions
import ProofFormalization.GlobalBudgets

/-!
# Dynamic endpoint histories and their actual cut counters

The forest is updated by creating an ordinary row's two waiting children,
or by processing a waiting node using its actual `ProcessedRow`. The cut
counter equality is proved from these updates, not assumed as a ledger field.
-/

namespace TailPacking.EndpointForest

open RowPacking PackingState

noncomputable section

/-- A refined processing step remembers the concrete row and split mark
whose cut is being counted, even when it occurs deep inside a history. -/
inductive CutStep (row : ProcessedRow) (theta : ℝ) : EndpointHistory → EndpointHistory → Prop
  | start (lower : (1 / 3 : ℝ) ≤ theta) (upper : theta ≤ (2 / 5 : ℝ)) :
      CutStep row theta (.waiting row.W row.H) (EndpointHistory.freshSplit row theta)
  | left {parentRow : ProcessedRow} {parentTheta : ℝ} {before after right : EndpointHistory}
      (step : CutStep row theta before after) :
      CutStep row theta (.processed parentRow parentTheta before right) (.processed parentRow parentTheta after right)
  | right {parentRow : ProcessedRow} {parentTheta : ℝ} {left before after : EndpointHistory}
      (step : CutStep row theta before after) :
      CutStep row theta (.processed parentRow parentTheta left before) (.processed parentRow parentTheta left after)

namespace CutStep

theorem toProcessStep {row : ProcessedRow} {theta : ℝ} {before after : EndpointHistory}
    (step : CutStep row theta before after) : EndpointHistory.ProcessStep before after := by
  induction step with
  | start lower upper => exact .start row theta lower upper
  | left step ih => exact .left ih
  | right step ih => exact .right ih

theorem cut_increment {row : ProcessedRow} {theta : ℝ} {before after : EndpointHistory}
    (step : CutStep row theta before after) : after.cutHeightSum = before.cutHeightSum + row.H := by
  induction step with
  | start lower upper => simp [EndpointHistory.freshSplit, EndpointHistory.cutHeightSum]
  | left step ih => simp only [EndpointHistory.cutHeightSum, ih]; ring
  | right step ih => simp only [EndpointHistory.cutHeightSum, ih]; ring

end CutStep

/-- One ordinary row, together with the actual two histories rooted at its
endpoint children. These dimensions are exactly the row's split dimensions. -/
structure OrdinaryTree where
  H : ℝ
  e : ℝ
  theta : ℝ
  left : EndpointHistory
  right : EndpointHistory
  height_pos : 0 < H
  endpoint_bound : e ≤ (1 + Geometry.eta) * H
  left_valid : left.Valid
  right_valid : right.Valid
  left_width : left.width = H
  right_width : right.width = H
  left_height : left.height = theta * e
  right_height : right.height = (1 - theta) * e

namespace OrdinaryTree

def cutSum (tree : OrdinaryTree) : ℝ := tree.H + tree.left.cutHeightSum + tree.right.cutHeightSum

def bornSemiperimeter (tree : OrdinaryTree) : ℝ := tree.left.totalSemiperimeter + tree.right.totalSemiperimeter

def create (H e theta : ℝ) (hH : 0 < H)
    (hreserve : (1 / 8 : ℝ) * H ^ (5 / 4 : ℝ) ≤ e)
    (hendpoint : e ≤ (1 + Geometry.eta) * H)
    (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ)) : OrdinaryTree := by
  have hc := endpoint_natural_width_closure hH hreserve hendpoint htLower htUpper
  exact ⟨H, e, theta, .waiting H (theta * e), .waiting H ((1 - theta) * e), hH, hendpoint,
    ⟨hc.1.1, by linarith [hc.1.2.1]⟩, ⟨hc.2.1, by linarith [hc.2.2.1]⟩, rfl, rfl, rfl, rfl⟩

theorem create_cutSum (H e theta : ℝ) (hH : 0 < H)
    (hreserve : (1 / 8 : ℝ) * H ^ (5 / 4 : ℝ) ≤ e)
    (hendpoint : e ≤ (1 + Geometry.eta) * H)
    (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ)) :
    (create H e theta hH hreserve hendpoint htLower htUpper).cutSum = H := by
  simp [create, cutSum, EndpointHistory.cutHeightSum]

def processLeft (tree : OrdinaryTree) (row : ProcessedRow) (theta : ℝ) (after : EndpointHistory)
    (step : CutStep row theta tree.left after) : OrdinaryTree :=
  { tree with
    left := after
    left_valid := step.toProcessStep.preserves_valid tree.left_valid
    left_width := step.toProcessStep.dimensions.1.trans tree.left_width
    left_height := step.toProcessStep.dimensions.2.trans tree.left_height }

def processRight (tree : OrdinaryTree) (row : ProcessedRow) (theta : ℝ) (after : EndpointHistory)
    (step : CutStep row theta tree.right after) : OrdinaryTree :=
  { tree with
    right := after
    right_valid := step.toProcessStep.preserves_valid tree.right_valid
    right_width := step.toProcessStep.dimensions.1.trans tree.right_width
    right_height := step.toProcessStep.dimensions.2.trans tree.right_height }

theorem processLeft_cutSum (tree : OrdinaryTree) (row : ProcessedRow) (theta : ℝ) (after : EndpointHistory)
    (step : CutStep row theta tree.left after) :
    (tree.processLeft row theta after step).cutSum = tree.cutSum + row.H := by
  simp only [processLeft, cutSum, step.cut_increment]
  ring

theorem processRight_cutSum (tree : OrdinaryTree) (row : ProcessedRow) (theta : ℝ) (after : EndpointHistory)
    (step : CutStep row theta tree.right after) :
    (tree.processRight row theta after step).cutSum = tree.cutSum + row.H := by
  simp only [processRight, cutSum, step.cut_increment]
  ring

theorem budgets (tree : OrdinaryTree) : tree.cutSum < 18 * tree.H ∧ tree.bornSemiperimeter < 55 * tree.H :=
  EndpointHistory.ordinary_row_actual_budgets tree.height_pos tree.endpoint_bound tree.left tree.right
    tree.left_valid tree.right_valid tree.left_width tree.right_width tree.left_height tree.right_height

end OrdinaryTree

abbrev Forest := List OrdinaryTree

def ordinaryHeight (forest : Forest) : ℝ := (forest.map OrdinaryTree.H).sum
def cutSum (forest : Forest) : ℝ := (forest.map OrdinaryTree.cutSum).sum
def bornSemiperimeter (forest : Forest) : ℝ := (forest.map OrdinaryTree.bornSemiperimeter).sum

theorem forest_budgets (forest : Forest) : cutSum forest ≤ 18 * ordinaryHeight forest ∧
    bornSemiperimeter forest ≤ 55 * ordinaryHeight forest := by
  induction forest with
  | nil => simp [cutSum, ordinaryHeight, bornSemiperimeter]
  | cons tree rest ih =>
      have h := tree.budgets
      simp only [cutSum, ordinaryHeight, bornSemiperimeter, List.map_cons, List.sum_cons] at *
      constructor <;> linarith [ih.1, ih.2, h.1, h.2]

/-- Actual creation or processing of endpoint histories. The two real
increments are fixed by the operation's own row height. -/
inductive ForestStep : Forest → Forest → ℝ → ℝ → Prop
  | ordinary (forest : Forest) (H e theta : ℝ) (hH : 0 < H)
      (hreserve : (1 / 8 : ℝ) * H ^ (5 / 4 : ℝ) ≤ e)
      (hendpoint : e ≤ (1 + Geometry.eta) * H)
      (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ)) :
      ForestStep forest (OrdinaryTree.create H e theta hH hreserve hendpoint htLower htUpper :: forest) H H
  | endpointLeft (tree : OrdinaryTree) (forest : Forest) (row : ProcessedRow) (theta : ℝ)
      (after : EndpointHistory) (step : CutStep row theta tree.left after) :
      ForestStep (tree :: forest) (tree.processLeft row theta after step :: forest) 0 row.H
  | endpointRight (tree : OrdinaryTree) (forest : Forest) (row : ProcessedRow) (theta : ℝ)
      (after : EndpointHistory) (step : CutStep row theta tree.right after) :
      ForestStep (tree :: forest) (tree.processRight row theta after step :: forest) 0 row.H
  | later {before after : Forest} {ordinary cut : ℝ} (head : OrdinaryTree)
      (step : ForestStep before after ordinary cut) :
      ForestStep (head :: before) (head :: after) ordinary cut

namespace ForestStep

theorem account_increments {before after : Forest} {ordinary cut : ℝ}
    (step : ForestStep before after ordinary cut) :
    ordinaryHeight after = ordinaryHeight before + ordinary ∧ cutSum after = cutSum before + cut := by
  induction step with
  | ordinary forest H e theta hH hreserve hendpoint htLower htUpper =>
      simp only [ordinaryHeight, cutSum, List.map_cons, List.sum_cons, OrdinaryTree.create_cutSum]
      constructor
      · change H + _ = _ + H
        ring
      · ring
  | endpointLeft tree forest row theta after step =>
      simp only [ordinaryHeight, cutSum, List.map_cons, List.sum_cons, OrdinaryTree.processLeft,
        OrdinaryTree.cutSum, step.cut_increment]
      constructor <;> ring
  | endpointRight tree forest row theta after step =>
      simp only [ordinaryHeight, cutSum, List.map_cons, List.sum_cons, OrdinaryTree.processRight,
        OrdinaryTree.cutSum, step.cut_increment]
      constructor <;> ring
  | later head step ih =>
      simp only [ordinaryHeight, cutSum, List.map_cons, List.sum_cons]
      simp only [ordinaryHeight, cutSum] at ih
      constructor <;> linarith [ih.1, ih.2]

end ForestStep


/-- The execution and its forest evolve together. Each extension supplies
an actual geometric transaction and an actual forest update with the same
row/cut increments. No total-budget inequality is a constructor argument. -/
inductive AccountedExecution (initial : State) : State → Forest → Prop
  | initial : AccountedExecution initial initial []
  | advance {before after : State} {beforeForest afterForest : Forest} {ordinary cut : ℝ}
      (previous : AccountedExecution initial before beforeForest)
      (forestStep : ForestStep beforeForest afterForest ordinary cut)
      (transaction : EndpointAccountTrace before after ordinary cut) :
      AccountedExecution initial after afterForest

namespace AccountedExecution

/-- Equality with the concrete forest accounts is derived by induction
through actual increments; it is not an assumed ledger in the state. -/
theorem actual_counters {initial state : State} {forest : Forest}
    (execution : AccountedExecution initial state forest) :
    EndpointAccountTrace initial state (ordinaryHeight forest) (cutSum forest) := by
  induction execution with
  | initial => exact EndpointAccountTrace.initial
  | advance previous forestStep transaction ih =>
      have h := ih.trans transaction
      rw [forestStep.account_increments.1, forestStep.account_increments.2]
      exact h

theorem valid {initial state : State} {forest : Forest} {side : ℝ}
    (execution : AccountedExecution initial state forest) (h : initial.Valid side) : state.Valid side :=
  execution.actual_counters.preserves_valid h

/-- This closes the conditional cut-budget input of `EndpointLedger` for
executions carrying their dynamically constructed endpoint forest. -/
theorem square_endpoint_budget {side : ℝ} (hs : 0 ≤ side) {state : State} {forest : Forest}
    (execution : AccountedExecution (State.initial side hs) state forest) :
    (∑ i ∈ PrimaryAreaBounds.endpointIds state,
      ((state.rectangles (.endpoint i)).width + (state.rectangles (.endpoint i)).height)) ≤
      55 * ordinaryHeight forest :=
  execution.actual_counters.square_endpoint_bound_of_cut_budget hs (forest_budgets forest).1

/-- Creating an ordinary root uses the actual row's height and actual
terminal width. Its transaction has already performed that one split. -/
theorem extend_ordinary {initial before after : State} {forest : Forest}
    (execution : AccountedExecution initial before forest) (row : RowOperation.PrescribedRow)
    (theta : ℝ) (hreserve : (1 / 8 : ℝ) * row.H ^ (5 / 4 : ℝ) ≤ row.endpoint)
    (hendpoint : row.endpoint ≤ (1 + Geometry.eta) * row.H)
    (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ))
    (transaction : EndpointAccountTrace before after row.H row.H) :
    AccountedExecution initial after
      (OrdinaryTree.create row.H row.endpoint theta row.height_pos hreserve hendpoint htLower htUpper :: forest) :=
  .advance execution (.ordinary forest row.H row.endpoint theta row.height_pos hreserve hendpoint htLower htUpper) transaction

/-- A descendant transaction consumes the same concrete processed row used
to update its waiting history node. The original root is retained. -/
theorem extend_endpoint_left {initial before after : State} {tree : OrdinaryTree} {forest : Forest}
    (execution : AccountedExecution initial before (tree :: forest)) (row : ProcessedRow)
    (theta : ℝ) (nextHistory : EndpointHistory) (step : CutStep row theta tree.left nextHistory)
    (transaction : EndpointAccountTrace before after 0 row.H) :
    AccountedExecution initial after (tree.processLeft row theta nextHistory step :: forest) :=
  .advance execution (.endpointLeft tree forest row theta nextHistory step) transaction

theorem extend_endpoint_right {initial before after : State} {tree : OrdinaryTree} {forest : Forest}
    (execution : AccountedExecution initial before (tree :: forest)) (row : ProcessedRow)
    (theta : ℝ) (nextHistory : EndpointHistory) (step : CutStep row theta tree.right nextHistory)
    (transaction : EndpointAccountTrace before after 0 row.H) :
    AccountedExecution initial after (tree.processRight row theta nextHistory step :: forest) :=
  .advance execution (.endpointRight tree forest row theta nextHistory step) transaction

end AccountedExecution

end

end TailPacking.EndpointForest
