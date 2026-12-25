import ProofFormalization.EndpointForest
import ProofFormalization.RowTransactionInterfaces

/-!
# Addresses of waiting endpoint nodes

An address identifies an actual waiting node, rather than merely matching
a numeric height budget. Processing at an address constructs the exact
history update using the given row's width and height.
-/

namespace TailPacking.EndpointForest

open RowPacking PackingState

noncomputable section

namespace EndpointHistory

def waitingAt : RowPacking.EndpointHistory → List Bool → Option (ℝ × ℝ)
  | .waiting W H, [] => some (W, H)
  | .waiting _ _, _ :: _ => none
  | .processed _ _ _ _, [] => none
  | .processed _ _ left right, bit :: rest => waitingAt (if bit then right else left) rest

def processAt : RowPacking.EndpointHistory → List Bool → ProcessedRow → ℝ → RowPacking.EndpointHistory
  | .waiting _ _, [], row, theta => RowPacking.EndpointHistory.freshSplit row theta
  | history@(.waiting _ _), _ :: _, _, _ => history
  | history@(.processed _ _ _ _), [], _, _ => history
  | .processed parentRow parentTheta left right, bit :: rest, row, theta =>
      if bit then .processed parentRow parentTheta left (processAt right rest row theta)
      else .processed parentRow parentTheta (processAt left rest row theta) right

/-- The waiting node's actual dimensions are exactly the row dimensions.
This hypothesis is what the endpoint-label mapping will supply. -/
theorem processAt_cutStep (history : RowPacking.EndpointHistory) (path : List Bool)
    (row : ProcessedRow) (theta : ℝ)
    (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ))
    (hwaiting : waitingAt history path = some (row.W, row.H)) :
    CutStep row theta history (processAt history path row theta) := by
  induction history generalizing path with
  | waiting W H =>
      cases path with
      | nil =>
          have hpair : (W, H) = (row.W, row.H) := Option.some.inj hwaiting
          have hW := congrArg Prod.fst hpair
          have hH := congrArg Prod.snd hpair
          dsimp at hW hH
          subst W
          subst H
          exact .start htLower htUpper
      | cons bit rest => simp [waitingAt] at hwaiting
  | processed parentRow parentTheta left right ihLeft ihRight =>
      cases path with
      | nil => simp [waitingAt] at hwaiting
      | cons bit rest =>
          cases bit with
          | false => exact .left (ihLeft rest hwaiting)
          | true => exact .right (ihRight rest hwaiting)

/-- After processing a waiting node, only its two immediate children become
new waiting addresses, and the parent address ceases to be waiting. -/
theorem waitingAt_processAt (history : RowPacking.EndpointHistory) (path : List Bool)
    (row : ProcessedRow) (theta : ℝ) {W H : ℝ}
    (hwaiting : waitingAt history path = some (W, H)) (query : List Bool) :
    waitingAt (processAt history path row theta) query =
      if query = path ++ [false] then some (row.H, theta * row.endpoint)
      else if query = path ++ [true] then some (row.H, (1 - theta) * row.endpoint)
      else if query = path then none else waitingAt history query := by
  induction history generalizing path query with
  | waiting W₀ H₀ =>
      cases path with
      | nil =>
          cases query with
          | nil => simp [waitingAt, processAt, RowPacking.EndpointHistory.freshSplit]
          | cons bit rest =>
              cases rest with
              | nil => cases bit <;> simp [waitingAt, processAt, RowPacking.EndpointHistory.freshSplit]
              | cons next rest => cases bit <;> simp [waitingAt, processAt, RowPacking.EndpointHistory.freshSplit]
      | cons bit rest => simp [waitingAt] at hwaiting
  | processed parentRow parentTheta left right ihLeft ihRight =>
      cases path with
      | nil => simp [waitingAt] at hwaiting
      | cons bit rest =>
          cases query with
          | nil => cases bit <;> simp [waitingAt, processAt]
          | cons queryBit queryRest =>
              cases bit <;> cases queryBit
              · simpa [waitingAt, processAt] using ihLeft rest hwaiting queryRest
              · simp [waitingAt, processAt]
              · simp [waitingAt, processAt]
              · simpa [waitingAt, processAt] using ihRight rest hwaiting queryRest

theorem waitingAt_children_empty (history : RowPacking.EndpointHistory) (path : List Bool)
    {W H : ℝ} (hwaiting : waitingAt history path = some (W, H)) (bit : Bool) :
    waitingAt history (path ++ [bit]) = none := by
  induction history generalizing path with
  | waiting W₀ H₀ =>
      cases path with
      | nil => simp [waitingAt]
      | cons next rest => simp [waitingAt] at hwaiting
  | processed parentRow parentTheta left right ihLeft ihRight =>
      cases path with
      | nil => simp [waitingAt] at hwaiting
      | cons next rest =>
          cases next with
          | false => exact ihLeft rest hwaiting
          | true => exact ihRight rest hwaiting

end EndpointHistory


structure Address where
  root : ℕ
  branch : Bool
  path : List Bool
  deriving DecidableEq

namespace Address

def child (address : Address) (bit : Bool) : Address :=
  { address with path := address.path ++ [bit] }

theorem child_ne_self (address : Address) (bit : Bool) : address.child bit ≠ address := by
  intro heq
  have hlen := congrArg (fun a : Address => a.path.length) heq
  simp [child] at hlen

theorem children_distinct (address : Address) : address.child false ≠ address.child true := by
  intro heq
  have hpath := congrArg Address.path heq
  simp [child] at hpath

end Address

def forestWaitingAt : Forest → Address → Option (ℝ × ℝ)
  | [], _ => none
  | tree :: _, ⟨0, branch, path⟩ => EndpointHistory.waitingAt (if branch then tree.right else tree.left) path
  | _ :: rest, ⟨root + 1, branch, path⟩ => forestWaitingAt rest ⟨root, branch, path⟩

theorem forestWaitingAt_root_lt (forest : Forest) (address : Address) {W H : ℝ}
    (hwaiting : forestWaitingAt forest address = some (W, H)) : address.root < forest.length := by
  induction forest generalizing address with
  | nil => simp [forestWaitingAt] at hwaiting
  | cons tree rest ih =>
      rcases address with ⟨root, branch, path⟩
      cases root with
      | zero => simp
      | succ root =>
          have h := ih ⟨root, branch, path⟩ hwaiting
          simpa using Nat.succ_lt_succ h

theorem forestWaitingAt_children_empty (forest : Forest) (address : Address) {W H : ℝ}
    (hwaiting : forestWaitingAt forest address = some (W, H)) (bit : Bool) :
    forestWaitingAt forest (address.child bit) = none := by
  induction forest generalizing address with
  | nil => simp [forestWaitingAt] at hwaiting
  | cons tree rest ih =>
      rcases address with ⟨root, branch, path⟩
      cases root with
      | zero =>
          exact EndpointHistory.waitingAt_children_empty _ path hwaiting bit
      | succ root => exact ih ⟨root, branch, path⟩ hwaiting

/-- A geometric endpoint whose stored address is waiting always has a real
forest update at precisely that address. The query formula identifies all
surviving nodes and the two new children. -/
theorem exists_process_at_address (forest : Forest) (address : Address)
    (row : ProcessedRow) (theta : ℝ)
    (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ))
    (hwaiting : forestWaitingAt forest address = some (row.W, row.H)) :
    ∃ after : Forest, ForestStep forest after 0 row.H ∧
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
              refine ⟨nextTree :: rest, ForestStep.endpointLeft tree rest row theta _ step, ?_⟩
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
              refine ⟨nextTree :: rest, ForestStep.endpointRight tree rest row theta _ step, ?_⟩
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
          obtain ⟨nextRest, step, hnext⟩ := ih ⟨root, branch, path⟩ hwaiting
          refine ⟨tree :: nextRest, ForestStep.later tree step, ?_⟩
          intro query
          rcases query with ⟨queryRoot, queryBranch, queryPath⟩
          cases queryRoot with
          | zero => simp [forestWaitingAt, Address.child, Address.mk.injEq]
          | succ queryRoot =>
              simpa [forestWaitingAt, Address.child, Address.mk.injEq] using hnext ⟨queryRoot, queryBranch, queryPath⟩


theorem forestWaitingAt_append_single (forest : Forest) (tree : OrdinaryTree) (address : Address) :
    forestWaitingAt (forest ++ [tree]) address =
      if address.root = forest.length then
        EndpointHistory.waitingAt (if address.branch then tree.right else tree.left) address.path
      else forestWaitingAt forest address := by
  induction forest generalizing address with
  | nil =>
      rcases address with ⟨root, branch, path⟩
      cases root <;> simp [forestWaitingAt]
  | cons head rest ih =>
      rcases address with ⟨root, branch, path⟩
      cases root with
      | zero => simp [forestWaitingAt]
      | succ root => simpa [forestWaitingAt] using ih ⟨root, branch, path⟩

theorem forestWaitingAt_none_of_root_ge (forest : Forest) (address : Address)
    (hroot : forest.length ≤ address.root) : forestWaitingAt forest address = none := by
  cases heq : forestWaitingAt forest address with
  | none => rfl
  | some dimensions =>
      rcases dimensions with ⟨W, H⟩
      have hlt := forestWaitingAt_root_lt forest address heq
      omega

theorem append_ordinary_step (forest : Forest) (H e theta : ℝ) (hH : 0 < H)
    (hreserve : (1 / 8 : ℝ) * H ^ (5 / 4 : ℝ) ≤ e)
    (hendpoint : e ≤ (1 + Geometry.eta) * H)
    (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ)) :
    ForestStep forest (forest ++ [OrdinaryTree.create H e theta hH hreserve hendpoint htLower htUpper]) H H := by
  induction forest with
  | nil => exact ForestStep.ordinary [] H e theta hH hreserve hendpoint htLower htUpper
  | cons head rest ih => exact ForestStep.later head ih

/-- The endpoint identifier is mapped to its actual waiting node. The
stored dimensions agree with the real rectangle in the current partition. -/
structure WaitingMap (state : State) (forest : Forest) where
  address : ℕ → Address
  lookup : ∀ id, PieceId.endpoint id ∈ state.active →
    forestWaitingAt forest (address id) =
      some ((state.rectangles (.endpoint id)).longSide, (state.rectangles (.endpoint id)).shortSide)
  injective : Set.InjOn address {id | PieceId.endpoint id ∈ state.active}

namespace WaitingMap

def initial (side : ℝ) (hs : 0 ≤ side) : WaitingMap (State.initial side hs) [] := by
  refine ⟨fun _ => ⟨0, false, []⟩, ?_, ?_⟩
  · intro id hid
    simp [State.initial] at hid
  · intro i hi j hj hij
    simp [State.initial] at hi

/-- Registry dimensions and this invariant automatically locate the exact
node needed for the forest processing step; no extra node-existence input
is required at activation. -/
theorem locate_processing_node {state : State} {forest : Forest} (mapping : WaitingMap state forest)
    (parentId : ℕ) (hactive : PieceId.endpoint parentId ∈ state.active)
    (row : ProcessedRow) (theta : ℝ)
    (hwidth : row.W = (state.rectangles (.endpoint parentId)).longSide)
    (hheight : row.H = (state.rectangles (.endpoint parentId)).shortSide)
    (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ)) :
    ∃ after : Forest, ForestStep forest after 0 row.H ∧
      ∀ query : Address, forestWaitingAt after query =
        if query = (mapping.address parentId).child false then some (row.H, theta * row.endpoint)
        else if query = (mapping.address parentId).child true then some (row.H, (1 - theta) * row.endpoint)
        else if query = mapping.address parentId then none else forestWaitingAt forest query := by
  apply exists_process_at_address forest (mapping.address parentId) row theta htLower htUpper
  rw [hwidth, hheight]
  exact mapping.lookup parentId hactive


def addAddresses (old : ℕ → Address) (leftId rightId : ℕ) (leftAddress rightAddress : Address) (id : ℕ) : Address :=
  if id = leftId then leftAddress else if id = rightId then rightAddress else old id

/-- General finite-label transport used by both ordinary-root creation and
endpoint-node processing. Only true waiting lookups and the explicit active
set transition are required. -/
def extendTwo {before : State} {beforeForest : Forest} (mapping : WaitingMap before beforeForest)
    (after : State) (afterForest : Forest) (retained : Set ℕ)
    (leftId rightId : ℕ) (leftAddress rightAddress : Address)
    (hids : leftId ≠ rightId) (haddresses : leftAddress ≠ rightAddress)
    (hactive : ∀ id, PieceId.endpoint id ∈ after.active ↔ id ∈ retained ∨ id = leftId ∨ id = rightId)
    (hretained : ∀ id ∈ retained, PieceId.endpoint id ∈ before.active)
    (hleftFresh : leftId ∉ retained) (hrightFresh : rightId ∉ retained)
    (havoid : ∀ id ∈ retained, mapping.address id ≠ leftAddress ∧ mapping.address id ≠ rightAddress)
    (hlookup : ∀ id ∈ retained, forestWaitingAt afterForest (mapping.address id) =
      some ((after.rectangles (.endpoint id)).longSide, (after.rectangles (.endpoint id)).shortSide))
    (hleft : forestWaitingAt afterForest leftAddress =
      some ((after.rectangles (.endpoint leftId)).longSide, (after.rectangles (.endpoint leftId)).shortSide))
    (hright : forestWaitingAt afterForest rightAddress =
      some ((after.rectangles (.endpoint rightId)).longSide, (after.rectangles (.endpoint rightId)).shortSide)) :
    WaitingMap after afterForest := by
  let newAddress := addAddresses mapping.address leftId rightId leftAddress rightAddress
  have hretainedNe (id : ℕ) (hid : id ∈ retained) : id ≠ leftId ∧ id ≠ rightId := by
    exact ⟨fun heq => hleftFresh (heq ▸ hid), fun heq => hrightFresh (heq ▸ hid)⟩
  have hretainedAddress (id : ℕ) (hid : id ∈ retained) : newAddress id = mapping.address id := by
    simp only [newAddress, addAddresses, if_neg (hretainedNe id hid).1, if_neg (hretainedNe id hid).2]
  have hleftAddress : newAddress leftId = leftAddress := by simp [newAddress, addAddresses]
  have hrightAddress : newAddress rightId = rightAddress := by simp [newAddress, addAddresses, hids.symm]
  have hcases (id : ℕ) (hid : PieceId.endpoint id ∈ after.active) :
      (id = leftId ∧ newAddress id = leftAddress) ∨
      (id = rightId ∧ newAddress id = rightAddress) ∨
      (id ∈ retained ∧ newAddress id = mapping.address id) := by
    rcases (hactive id).mp hid with hold | rfl | rfl
    · exact Or.inr (Or.inr ⟨hold, hretainedAddress id hold⟩)
    · exact Or.inl ⟨rfl, hleftAddress⟩
    · exact Or.inr (Or.inl ⟨rfl, hrightAddress⟩)
  refine ⟨newAddress, ?_, ?_⟩
  · intro id hid
    rcases hcases id hid with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨hold, heq⟩
    · rw [heq]; exact hleft
    · rw [heq]; exact hright
    · rw [heq]; exact hlookup id hold
  · intro i hi j hj hij
    rcases hcases i hi with ⟨rfl, hiAddr⟩ | ⟨rfl, hiAddr⟩ | ⟨hiOld, hiAddr⟩
    · rcases hcases j hj with ⟨rfl, hjAddr⟩ | ⟨rfl, hjAddr⟩ | ⟨hjOld, hjAddr⟩
      · rfl
      · exact False.elim (haddresses (by rwa [hiAddr, hjAddr] at hij))
      · exact False.elim ((havoid j hjOld).1 (by rw [hiAddr, hjAddr] at hij; exact hij.symm))
    · rcases hcases j hj with ⟨rfl, hjAddr⟩ | ⟨rfl, hjAddr⟩ | ⟨hjOld, hjAddr⟩
      · exact False.elim (haddresses (by rw [hiAddr, hjAddr] at hij; exact hij.symm))
      · rfl
      · exact False.elim ((havoid j hjOld).2 (by rw [hiAddr, hjAddr] at hij; exact hij.symm))
    · rcases hcases j hj with ⟨rfl, hjAddr⟩ | ⟨rfl, hjAddr⟩ | ⟨hjOld, hjAddr⟩
      · exact False.elim ((havoid i hiOld).1 (by rwa [hiAddr, hjAddr] at hij))
      · exact False.elim ((havoid i hiOld).2 (by rwa [hiAddr, hjAddr] at hij))
      · exact mapping.injective (hretained i hiOld) (hretained j hjOld) (by rwa [hiAddr, hjAddr] at hij)

/-- The concrete lookup formula makes updating the ID-to-node invariant
possible after an endpoint row is processed and split. The state transition
premises are precisely those exported by `RowTransactionInterfaces`. -/
def processEndpoint {before : State} {beforeForest : Forest} (mapping : WaitingMap before beforeForest)
    (after : State) (afterForest : Forest) (parentId leftId rightId : ℕ)
    (hparent : PieceId.endpoint parentId ∈ before.active) (row : ProcessedRow) (theta : ℝ)
    (hids : leftId ≠ rightId)
    (hleftFresh : PieceId.endpoint leftId ∉ before.active) (hrightFresh : PieceId.endpoint rightId ∉ before.active)
    (hactive : ∀ id, PieceId.endpoint id ∈ after.active ↔
      (PieceId.endpoint id ∈ before.active ∧ id ≠ parentId) ∨ id = leftId ∨ id = rightId)
    (hgeometry : ∀ id, PieceId.endpoint id ∈ before.active → id ≠ parentId →
      after.rectangles (.endpoint id) = before.rectangles (.endpoint id))
    (hleftDimensions : ((after.rectangles (.endpoint leftId)).longSide, (after.rectangles (.endpoint leftId)).shortSide) =
      (row.H, theta * row.endpoint))
    (hrightDimensions : ((after.rectangles (.endpoint rightId)).longSide, (after.rectangles (.endpoint rightId)).shortSide) =
      (row.H, (1 - theta) * row.endpoint))
    (hlookup : ∀ query : Address, forestWaitingAt afterForest query =
      if query = (mapping.address parentId).child false then some (row.H, theta * row.endpoint)
      else if query = (mapping.address parentId).child true then some (row.H, (1 - theta) * row.endpoint)
      else if query = mapping.address parentId then none else forestWaitingAt beforeForest query) :
    WaitingMap after afterForest := by
  let retained : Set ℕ := {id | PieceId.endpoint id ∈ before.active ∧ id ≠ parentId}
  have hparentLookup := mapping.lookup parentId hparent
  have havoid : ∀ id ∈ retained, mapping.address id ≠ (mapping.address parentId).child false ∧
      mapping.address id ≠ (mapping.address parentId).child true := by
    intro id hid
    have hlookupId := mapping.lookup id hid.1
    constructor
    · intro heq
      rw [heq, forestWaitingAt_children_empty beforeForest _ hparentLookup false] at hlookupId
      cases hlookupId
    · intro heq
      rw [heq, forestWaitingAt_children_empty beforeForest _ hparentLookup true] at hlookupId
      cases hlookupId
  refine extendTwo mapping after afterForest retained leftId rightId
    ((mapping.address parentId).child false) ((mapping.address parentId).child true)
    hids (Address.children_distinct _) hactive (fun id hid => hid.1)
    (fun hid => hleftFresh hid.1) (fun hid => hrightFresh hid.1) havoid ?_ ?_ ?_
  · intro id hid
    have hne : mapping.address id ≠ mapping.address parentId :=
      fun heq => hid.2 (mapping.injective hid.1 hparent heq)
    rw [hlookup, if_neg (havoid id hid).1, if_neg (havoid id hid).2, if_neg hne,
      hgeometry id hid.1 hid.2]
    exact mapping.lookup id hid.1
  · rw [hlookup, if_pos rfl, hleftDimensions]
  · rw [hlookup, if_neg (Address.children_distinct _).symm, if_pos rfl, hrightDimensions]


/-- Ordinary roots are appended, preserving the root coordinates of every
older endpoint address. Both new children receive their actual new IDs. -/
def createOrdinary {before : State} {beforeForest : Forest} (mapping : WaitingMap before beforeForest)
    (after : State) (row : RowOperation.PrescribedRow) (theta : ℝ)
    (hreserve : (1 / 8 : ℝ) * row.H ^ (5 / 4 : ℝ) ≤ row.endpoint)
    (hendpoint : row.endpoint ≤ (1 + Geometry.eta) * row.H)
    (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ))
    (leftId rightId : ℕ) (hids : leftId ≠ rightId)
    (hleftFresh : PieceId.endpoint leftId ∉ before.active) (hrightFresh : PieceId.endpoint rightId ∉ before.active)
    (hactive : ∀ id, PieceId.endpoint id ∈ after.active ↔
      PieceId.endpoint id ∈ before.active ∨ id = leftId ∨ id = rightId)
    (hgeometry : ∀ id, PieceId.endpoint id ∈ before.active →
      after.rectangles (.endpoint id) = before.rectangles (.endpoint id))
    (hleftDimensions : ((after.rectangles (.endpoint leftId)).longSide, (after.rectangles (.endpoint leftId)).shortSide) =
      (row.H, theta * row.endpoint))
    (hrightDimensions : ((after.rectangles (.endpoint rightId)).longSide, (after.rectangles (.endpoint rightId)).shortSide) =
      (row.H, (1 - theta) * row.endpoint)) :
    WaitingMap after (beforeForest ++
      [OrdinaryTree.create row.H row.endpoint theta row.height_pos hreserve hendpoint htLower htUpper]) := by
  let newTree := OrdinaryTree.create row.H row.endpoint theta row.height_pos hreserve hendpoint htLower htUpper
  let leftAddress : Address := ⟨beforeForest.length, false, []⟩
  let rightAddress : Address := ⟨beforeForest.length, true, []⟩
  let retained : Set ℕ := {id | PieceId.endpoint id ∈ before.active}
  have hroot (id : ℕ) (hid : id ∈ retained) : (mapping.address id).root < beforeForest.length :=
    forestWaitingAt_root_lt beforeForest (mapping.address id) (mapping.lookup id hid)
  have havoid : ∀ id ∈ retained, mapping.address id ≠ leftAddress ∧ mapping.address id ≠ rightAddress := by
    intro id hid
    constructor
    · intro heq
      have heqRoot := congrArg Address.root heq
      dsimp [leftAddress] at heqRoot
      have h := hroot id hid
      omega
    · intro heq
      have heqRoot := congrArg Address.root heq
      dsimp [rightAddress] at heqRoot
      have h := hroot id hid
      omega
  refine extendTwo mapping after (beforeForest ++ [newTree]) retained leftId rightId leftAddress rightAddress
    hids (by intro heq; have h := congrArg Address.branch heq; cases h)
    hactive (fun id hid => hid) hleftFresh hrightFresh havoid ?_ ?_ ?_
  · intro id hid
    rw [forestWaitingAt_append_single, if_neg (ne_of_lt (hroot id hid)), hgeometry id hid]
    exact mapping.lookup id hid
  · rw [forestWaitingAt_append_single, hleftDimensions]
    simp [leftAddress, newTree, OrdinaryTree.create, EndpointHistory.waitingAt]
  · rw [forestWaitingAt_append_single, hrightDimensions]
    simp [rightAddress, newTree, OrdinaryTree.create, EndpointHistory.waitingAt]

end WaitingMap


theorem AccountedExecution.extend_ordinary_append {initial before after : State} {forest : Forest}
    (execution : AccountedExecution initial before forest) (row : RowOperation.PrescribedRow)
    (theta : ℝ) (hreserve : (1 / 8 : ℝ) * row.H ^ (5 / 4 : ℝ) ≤ row.endpoint)
    (hendpoint : row.endpoint ≤ (1 + Geometry.eta) * row.H)
    (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ))
    (transaction : EndpointAccountTrace before after row.H row.H) :
    AccountedExecution initial after (forest ++
      [OrdinaryTree.create row.H row.endpoint theta row.height_pos hreserve hendpoint htLower htUpper]) :=
  .advance execution (append_ordinary_step forest row.H row.endpoint theta row.height_pos hreserve hendpoint htLower htUpper) transaction

end

end TailPacking.EndpointForest
