import Mathlib

/-!
# Exact local row geometry and finite-generation endpoint budgets

This file formalizes the algebraic parts of Sections 2 and 3 of
`research/large_tail_paper.tex`.  It does not assert that the asymptotic
admissibility estimates, the random construction, or the infinite packing
have been formalized.  Width bounds and generation inequalities are explicit
hypotheses; the paper must supply them for its geometric construction.
-/

namespace TailPacking.Geometry

noncomputable section

def eta : ℝ := 1 / 200

def contraction : ℝ := 1206 / 1399

def budgetFactor : ℝ := (2 + eta) / (1 - contraction)

/-- The nonnegative integer demand of a row; `reserve` is `c * H ^ p`
in the paper. -/
def rowDemand (W reserve maxWidth : ℝ) : ℕ :=
  ⌊(W - reserve) / maxWidth⌋₊

theorem constants_checked :
    0 < eta ∧ 0 < contraction ∧ contraction < (87 / 100 : ℝ) ∧
      contraction = 6 * (1 + eta) / (7 - eta) ∧ budgetFactor < 16 := by
  norm_num [eta, contraction, budgetFactor]

/-- The reserve does not reduce the demand below the ordinary width-to-height
floor, provided the maximum tile width is smaller by at least the reserve. -/
theorem row_ratio_lower_bound {W H reserve maxWidth : ℝ}
    (hH : 0 < H) (hW : H ≤ W) (hr : 0 ≤ reserve)
    (ha : 0 < maxWidth) (haH : maxWidth ≤ H - reserve) :
    W / H ≤ (W - reserve) / maxWidth := by
  apply (div_le_div_iff₀ hH ha).2
  have hW0 : 0 ≤ W := le_trans (le_of_lt hH) hW
  have hmul := mul_le_mul_of_nonneg_left haH hW0
  have hreserve := mul_le_mul_of_nonneg_right hW hr
  nlinarith

theorem row_demand_floor_lower_bound {W H reserve maxWidth : ℝ}
    (hH : 0 < H) (hW : H ≤ W) (hr : 0 ≤ reserve)
    (ha : 0 < maxWidth) (haH : maxWidth ≤ H - reserve) :
    ⌊W / H⌋₊ ≤ rowDemand W reserve maxWidth := by
  exact Nat.floor_mono (row_ratio_lower_bound hH hW hr ha haH)

/-- Positivity, including the case where `W / H` is an integer. -/
theorem row_demand_positive {W H reserve maxWidth : ℝ}
    (hH : 0 < H) (hW : H ≤ W) (hr : 0 ≤ reserve)
    (ha : 0 < maxWidth) (haH : maxWidth ≤ H - reserve) :
    1 ≤ rowDemand W reserve maxWidth := by
  have hratio : (1 : ℝ) ≤ W / H := (le_div_iff₀ hH).2 (by simpa using hW)
  have hf : 1 ≤ ⌊W / H⌋₊ := Nat.le_floor (by simpa using hratio)
  exact hf.trans (row_demand_floor_lower_bound hH hW hr ha haH)

/-- General integer ratio bound, used with `n = 2` for the first endpoint
child in the two-generation argument. -/
theorem row_demand_at_least_of_ratio {W H reserve maxWidth : ℝ}
    (hH : 0 < H) (hW : H ≤ W) (hr : 0 ≤ reserve)
    (ha : 0 < maxWidth) (haH : maxWidth ≤ H - reserve)
    (n : ℕ) (hn : (n : ℝ) * H ≤ W) : n ≤ rowDemand W reserve maxWidth := by
  have hratio : (n : ℝ) ≤ W / H := (le_div_iff₀ hH).2 hn
  exact (Nat.le_floor hratio).trans (row_demand_floor_lower_bound hH hW hr ha haH)

/-- The exact demand bound from Lemma 2.2 before insertion of the natural
width bound `W ≤ C * H ^ (1 / p)`. -/
theorem row_demand_upper_bound {W H reserve maxWidth : ℝ}
    (hH : 0 < H) (hr : 0 ≤ reserve) (hWr : 0 ≤ W - reserve)
    (haH : H / 2 ≤ maxWidth) :
    (rowDemand W reserve maxWidth : ℝ) ≤ 2 * W / H := by
  have ha : 0 < maxWidth := by linarith
  have hW : 0 ≤ W := by linarith
  have hfloor : (rowDemand W reserve maxWidth : ℝ) ≤ (W - reserve) / maxWidth :=
    Nat.floor_le (div_nonneg hWr (le_of_lt ha))
  have hratio : (W - reserve) / maxWidth ≤ (2 * W) / H := by
    apply (div_le_div_iff₀ ha hH).2
    have hmul := mul_le_mul_of_nonneg_right haH hW
    have hreserve := mul_nonneg hr (le_of_lt hH)
    nlinarith
  exact hfloor.trans hratio

/-- Any widths between the specified minimum and maximum fit the row.
The result depends on the number of widths, not their order or adjacency.
The endpoint is defined by subtraction, so the width partition is exact. -/
theorem row_endpoint_bounds {W reserve minWidth maxWidth : ℝ}
    (ha : 0 < maxWidth) (hWr : 0 ≤ W - reserve)
    (width : Fin (rowDemand W reserve maxWidth) → ℝ)
    (hmin : ∀ i, minWidth ≤ width i) (hmax : ∀ i, width i ≤ maxWidth) :
    reserve ≤ W - ∑ i, width i ∧
      W - ∑ i, width i < reserve + maxWidth +
        (rowDemand W reserve maxWidth : ℝ) * (maxWidth - minWidth) := by
  let k := rowDemand W reserve maxWidth
  have hnonneg : 0 ≤ (W - reserve) / maxWidth := div_nonneg hWr (le_of_lt ha)
  have hfloor : (k : ℝ) ≤ (W - reserve) / maxWidth := Nat.floor_le hnonneg
  have hfloor' : (W - reserve) / maxWidth < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hleft : (k : ℝ) * maxWidth ≤ W - reserve := (le_div_iff₀ ha).1 hfloor
  have hright : W - reserve < ((k : ℝ) + 1) * maxWidth :=
    (div_lt_iff₀ ha).1 hfloor'
  have hsumUpper : (∑ i, width i) ≤ (k : ℝ) * maxWidth := by
    calc
      (∑ i, width i) ≤ ∑ _ : Fin k, maxWidth := Finset.sum_le_sum (by simpa using hmax)
      _ = (k : ℝ) * maxWidth := by simp
  have hsumLower : (k : ℝ) * minWidth ≤ ∑ i, width i := by
    calc
      (k : ℝ) * minWidth = ∑ _ : Fin k, minWidth := by simp
      _ ≤ ∑ i, width i := Finset.sum_le_sum (by simpa using hmin)
  constructor <;> dsimp [k] at * <;> nlinarith

/-- Numerical part of the causal height decrease after one endpoint split. -/
theorem endpoint_child_heights {H e theta : ℝ}
    (hH : 0 < H) (he : 0 ≤ e) (heH : e ≤ (1 + eta) * H)
    (hthetaLower : (1 / 3 : ℝ) ≤ theta) (hthetaUpper : theta ≤ (2 / 5 : ℝ)) :
    0 ≤ theta * e ∧ 0 ≤ (1 - theta) * e ∧
      theta * e < H / 2 ∧ (1 - theta) * e < (3 / 4 : ℝ) * H := by
  dsimp [eta] at *
  have hfirst := mul_le_mul_of_nonneg_right hthetaUpper he
  have hsecond := mul_le_mul_of_nonneg_right hthetaLower he
  have ht0 : 0 ≤ theta := by linarith
  have ht1 : 0 ≤ 1 - theta := by linarith
  refine ⟨mul_nonneg ht0 he, mul_nonneg ht1 he, ?_, ?_⟩ <;> nlinarith

/-- The lower reserve propagates to both children of a split. -/
theorem endpoint_child_reserve {reserve e theta : ℝ}
    (hr : 0 ≤ reserve) (he : reserve ≤ e)
    (hthetaLower : (1 / 3 : ℝ) ≤ theta) (hthetaUpper : theta ≤ (2 / 5 : ℝ)) :
    reserve / 3 ≤ theta * e ∧ reserve / 3 ≤ (1 - theta) * e := by
  have he0 : 0 ≤ e := hr.trans he
  have hfirst := mul_le_mul_of_nonneg_right hthetaLower he0
  have hsecond := mul_le_mul_of_nonneg_right hthetaUpper he0
  constructor <;> nlinarith

/-- The two affine estimates in Lemma 3.2 imply the claimed exact contraction.
No division by `H` is required, so even the zero-height boundary is harmless. -/
theorem two_generation_contraction {H e E : ℝ}
    (hfirst : E ≤ (1 + eta) * e)
    (hsecond : E ≤ 2 * H - (4 / 3 : ℝ) * (1 - eta) * e) :
    E ≤ contraction * H := by
  dsimp [eta, contraction] at *
  linarith

/-- The second affine estimate can be obtained from the actual width removal
inequalities of the two children.  An unprocessed child's endpoint
contribution can be set to zero whenever these same inequalities hold. -/
theorem grandchildren_removed_width_bound {H e theta e₁ e₂ : ℝ}
    (he : 0 ≤ e) (htheta : (1 / 3 : ℝ) ≤ theta)
    (h₁ : e₁ ≤ H - 2 * (1 - eta) * (theta * e))
    (h₂ : e₂ ≤ H - (1 - eta) * ((1 - theta) * e)) :
    e₁ + e₂ ≤ 2 * H - (4 / 3 : ℝ) * (1 - eta) * e := by
  have hmul := mul_le_mul_of_nonneg_right htheta he
  dsimp [eta] at *
  nlinarith

/-- This checks precisely why setting an uncreated grandchild contribution to
zero preserves the width-removal estimates in a truncated tree. -/
theorem unprocessed_child_bounds_nonnegative {H e theta : ℝ}
    (hH : 0 < H) (he : 0 ≤ e) (heH : e ≤ (1 + eta) * H)
    (hthetaLower : (1 / 3 : ℝ) ≤ theta) (hthetaUpper : theta ≤ (2 / 5 : ℝ)) :
    0 ≤ H - 2 * (1 - eta) * (theta * e) ∧
      0 ≤ H - (1 - eta) * ((1 - theta) * e) := by
  obtain ⟨h₁0, h₂0, h₁, h₂⟩ := endpoint_child_heights hH he heH hthetaLower hthetaUpper
  dsimp [eta] at *
  constructor <;> nlinarith

/-- A finite telescoping potential for even generations.  The final-generation
term is retained, avoiding any assumption about infinite trees or convergence. -/
theorem even_generation_potential (S : ℕ → ℝ)
    (htwo : ∀ n, S (n + 2) ≤ contraction * S n) (N : ℕ) :
    (1 - contraction) * (∑ j ∈ Finset.range N, S (2 * j)) + S (2 * N) ≤ S 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ]
      have hnext := htwo (2 * N)
      have hind : 2 * (N + 1) = 2 * N + 2 := by omega
      rw [hind]
      nlinarith

/-- Every finite initial set of pairs of generations has the paper's budget.
Here `S n` is the total shorter-side length of created nodes at depth `n`. -/
theorem paired_generation_budget (S : ℕ → ℝ)
    (hnonneg : ∀ n, 0 ≤ S n)
    (hone : ∀ n, S (n + 1) ≤ (1 + eta) * S n)
    (htwo : ∀ n, S (n + 2) ≤ contraction * S n) (N : ℕ) :
    (∑ j ∈ Finset.range N, (S (2 * j) + S (2 * j + 1))) ≤ budgetFactor * S 0 := by
  have hpotential := even_generation_potential S htwo N
  have hsum : (1 - contraction) * (∑ j ∈ Finset.range N, S (2 * j)) ≤ S 0 := by
    linarith [hnonneg (2 * N)]
  have hpairs :
      (∑ j ∈ Finset.range N, (S (2 * j) + S (2 * j + 1))) ≤
        (2 + eta) * (∑ j ∈ Finset.range N, S (2 * j)) := by
    calc
      _ ≤ ∑ j ∈ Finset.range N, ((2 + eta) * S (2 * j)) := by
        apply Finset.sum_le_sum
        intro j hj
        linarith [hone (2 * j)]
      _ = _ := by rw [Finset.mul_sum]
  dsimp [eta, contraction, budgetFactor] at *
  norm_num at *
  linarith

theorem sum_paired_generations (S : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range (2 * N), S n) =
      ∑ j ∈ Finset.range N, (S (2 * j) + S (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hind : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
      rw [hind, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ]
      ring

/-- The endpoint budget for an arbitrary finite prefix of generations,
including an empty forest and a truncation between two consecutive depths. -/
theorem finite_generation_budget (S : ℕ → ℝ)
    (hnonneg : ∀ n, 0 ≤ S n)
    (hone : ∀ n, S (n + 1) ≤ (1 + eta) * S n)
    (htwo : ∀ n, S (n + 2) ≤ contraction * S n) (N : ℕ) :
    (∑ n ∈ Finset.range N, S n) ≤ budgetFactor * S 0 := by
  calc
    _ ≤ ∑ n ∈ Finset.range (2 * N), S n := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.range_mono (by omega)
      · intro i hi hnot
        exact hnonneg i
    _ = _ := sum_paired_generations S N
    _ ≤ _ := paired_generation_budget S hnonneg hone htwo N

theorem finite_generation_budget_strict (S : ℕ → ℝ)
    (hroot : 0 < S 0) (hnonneg : ∀ n, 0 ≤ S n)
    (hone : ∀ n, S (n + 1) ≤ (1 + eta) * S n)
    (htwo : ∀ n, S (n + 2) ≤ contraction * S n) (N : ℕ) :
    (∑ n ∈ Finset.range N, S n) < 16 * S 0 := by
  have hbudget := finite_generation_budget S hnonneg hone htwo N
  have hfactor : budgetFactor < 16 := by norm_num [budgetFactor, eta, contraction]
  exact hbudget.trans_lt (mul_lt_mul_of_pos_right hfactor hroot)

/-- Numerical conversion from a shorter-side budget to the cut-height and
semiperimeter budgets used later in the paper. -/
theorem ordinary_row_budget_constants {H e cutHeights semiperimeters : ℝ}
    (hH : 0 < H) (heH : e ≤ (1 + eta) * H)
    (hcuts : cutHeights ≤ H + 16 * e)
    (hperimeters : semiperimeters ≤ (3 + eta) * cutHeights) :
    cutHeights < 18 * H ∧ semiperimeters < 55 * H ∧
      cutHeights < 125 * H ∧ semiperimeters < 125 * H := by
  dsimp [eta] at *
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- A finite created endpoint tree. `empty` records a child that has not been
created. A node label is its shorter-side length. No future nodes are added
when checking the budget. -/
inductive EndpointTree where
  | empty
  | node (shortSide : ℝ) (left right : EndpointTree)

namespace EndpointTree

def rootHeight : EndpointTree → ℝ
  | empty => 0
  | node H _ _ => H

def generationSum : EndpointTree → ℕ → ℝ
  | empty, _ => 0
  | node H _ _, 0 => H
  | node _ left right, n + 1 => generationSum left n + generationSum right n

def totalHeight : EndpointTree → ℝ
  | empty => 0
  | node H left right => H + totalHeight left + totalHeight right

def depth : EndpointTree → ℕ
  | empty => 0
  | node _ left right => max (depth left) (depth right) + 1

/-- These are precisely the nonnegativity, one-generation, and two-generation
inequalities required at each created node. They are explicit geometric
conditions, not conclusions about an as-yet unconstructed random process. -/
def Controlled : EndpointTree → Prop
  | empty => True
  | node H left right =>
      0 ≤ H ∧ Controlled left ∧ Controlled right ∧
      generationSum left 0 + generationSum right 0 ≤ (1 + eta) * H ∧
      generationSum left 1 + generationSum right 1 ≤ contraction * H

theorem generationSum_zero (tree : EndpointTree) :
    generationSum tree 0 = rootHeight tree := by
  cases tree <;> rfl

theorem generationSum_nonnegative (tree : EndpointTree) (h : Controlled tree)
    (n : ℕ) : 0 ≤ generationSum tree n := by
  induction tree generalizing n with
  | empty => simp [generationSum]
  | node H left right ihLeft ihRight =>
      obtain ⟨hH, hLeft, hRight, hone, htwo⟩ := h
      cases n with
      | zero => exact hH
      | succ n => exact add_nonneg (ihLeft hLeft n) (ihRight hRight n)

theorem generationSum_one_step (tree : EndpointTree) (h : Controlled tree)
    (n : ℕ) : generationSum tree (n + 1) ≤ (1 + eta) * generationSum tree n := by
  induction tree generalizing n with
  | empty => simp [generationSum]
  | node H left right ihLeft ihRight =>
      obtain ⟨hH, hLeft, hRight, hone, htwo⟩ := h
      cases n with
      | zero => exact hone
      | succ n =>
          simp only [generationSum]
          linarith [ihLeft hLeft n, ihRight hRight n]

theorem generationSum_two_steps (tree : EndpointTree) (h : Controlled tree)
    (n : ℕ) : generationSum tree (n + 2) ≤ contraction * generationSum tree n := by
  induction tree generalizing n with
  | empty => simp [generationSum]
  | node H left right ihLeft ihRight =>
      obtain ⟨hH, hLeft, hRight, hone, htwo⟩ := h
      cases n with
      | zero => exact htwo
      | succ n =>
          simp only [generationSum]
          linarith [ihLeft hLeft n, ihRight hRight n]

/-- All created nodes are counted once by summing generations through any
depth at least as large as the finite tree. -/
theorem totalHeight_eq_sum_generations (tree : EndpointTree) (N : ℕ)
    (hdepth : depth tree ≤ N) :
    totalHeight tree = ∑ n ∈ Finset.range N, generationSum tree n := by
  induction tree generalizing N with
  | empty => simp [totalHeight, generationSum]
  | node H left right ihLeft ihRight =>
      cases N with
      | zero => simp [depth] at hdepth
      | succ N =>
          have hLeft : depth left ≤ N := by simp only [depth] at hdepth; omega
          have hRight : depth right ≤ N := by simp only [depth] at hdepth; omega
          rw [Finset.sum_range_succ']
          simp only [generationSum, Finset.sum_add_distrib, totalHeight]
          rw [ihLeft N hLeft, ihRight N hRight]
          ring

/-- Corollary 3.3 for an actual finite binary tree with the checked local
conditions. This includes the empty tree and arbitrary incomplete subtrees. -/
theorem finite_tree_budget (tree : EndpointTree) (h : Controlled tree) :
    totalHeight tree ≤ budgetFactor * rootHeight tree := by
  rw [totalHeight_eq_sum_generations tree (depth tree) le_rfl]
  have hbudget := finite_generation_budget (generationSum tree)
    (generationSum_nonnegative tree h) (generationSum_one_step tree h)
    (generationSum_two_steps tree h) (depth tree)
  simpa only [generationSum_zero] using hbudget

theorem finite_tree_budget_strict (tree : EndpointTree) (h : Controlled tree)
    (hroot : 0 < rootHeight tree) :
    totalHeight tree < 16 * rootHeight tree := by
  have hfactor : budgetFactor < 16 := by norm_num [budgetFactor, eta, contraction]
  exact (finite_tree_budget tree h).trans_lt (mul_lt_mul_of_pos_right hfactor hroot)

/-- The same estimate summed over finitely many roots, as in the paper's
endpoint forest. The list representation also permits no roots. -/
theorem finite_forest_budget (forest : List EndpointTree)
    (h : ∀ tree ∈ forest, Controlled tree) :
    (forest.map totalHeight).sum ≤ budgetFactor * (forest.map rootHeight).sum := by
  induction forest with
  | nil => simp
  | cons tree forest ih =>
      have htree := finite_tree_budget tree (h tree (by simp))
      have hrest := ih (by intro t ht; exact h t (by simp [ht]))
      simp only [List.map_cons, List.sum_cons]
      linarith

end EndpointTree

end

end TailPacking.Geometry
