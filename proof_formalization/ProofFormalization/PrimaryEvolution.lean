import ProofFormalization.RowTransactionInterfaces
import ProofFormalization.RectangleOrientation
import ProofFormalization.PrimaryAreaBounds

/-!
# The actual primary rectangle during row transactions

The primary component is read from the stored geometric state. The aspect
ratio invariant follows from its exact new dimensions after a main strip.
-/

namespace TailPacking.PackingState

open Set Filter

noncomputable section

namespace Rectangle

def Balanced (r : Rectangle) : Prop :=
  0 < r.shortSide ∧ r.longSide ≤ 2 * r.shortSide

theorem map_shortSide (r : Rectangle) (x y : ℝ) (swapped : Bool) :
    (r.map x y swapped).shortSide = r.shortSide := by
  cases swapped <;> simp [map, shortSide, min_comm]

theorem map_longSide (r : Rectangle) (x y : ℝ) (swapped : Bool) :
    (r.map x y swapped).longSide = r.longSide := by
  cases swapped <;> simp [map, longSide, max_comm]

theorem map_balanced (r : Rectangle) (x y : ℝ) (swapped : Bool) :
    (r.map x y swapped).Balanced ↔ r.Balanced := by
  simp only [Balanced, map_shortSide, map_longSide]

end Rectangle

namespace MainRowOperation

theorem start_primary_rectangle (state : State) (row : RowOperation.PrescribedRow)
    (longSide : ℝ) (hfit : row.H ≤ longSide) (x y : ℝ) (swapped : Bool) (endpointId : ℕ) :
    (start state row longSide hfit x y swapped endpointId).rectangles .primary =
      (localRectangle row longSide hfit (Sum.inr ())).map x y swapped := by
  change (state.refineFamily .primary (labels row endpointId)
    (mappedRectangle row longSide hfit x y swapped)).rectangles
      (labels row endpointId (Sum.inr ())) = _
  rw [State.refineFamily_rectangle_at state .primary _ _ (labels_injective row endpointId)]
  rfl

theorem start_primary_active (state : State) (row : RowOperation.PrescribedRow)
    (longSide : ℝ) (hfit : row.H ≤ longSide) (x y : ℝ) (swapped : Bool) (endpointId : ℕ) :
    PieceId.primary ∈ (start state row longSide hfit x y swapped endpointId).active :=
  State.refineFamily_new_label state .primary _ _ (Sum.inr ())

theorem startAndSplit_primary_rectangle (state : State) (forbidden : Finset PieceId)
    (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) :
    (startAndSplit state forbidden row longSide hfit x y swapped theta ht₀ ht₁).rectangles .primary =
      (localRectangle row longSide hfit (Sum.inr ())).map x y swapped := by
  rw [startAndSplit, startAvoiding, splitPlacedTerminal_old_rectangle _ _ _ _ _ _ _ _ _ _
    (start_primary_active state row longSide hfit x y swapped _) (by simp)]
  exact start_primary_rectangle state row longSide hfit x y swapped _

theorem startAndSplit_primary_active (state : State) (forbidden : Finset PieceId)
    (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1) :
    PieceId.primary ∈ (startAndSplit state forbidden row longSide hfit x y swapped theta ht₀ ht₁).active := by
  rw [startAndSplit, splitPlacedTerminal_active_iff]
  exact Or.inl ⟨start_primary_active state row longSide hfit x y swapped _, by simp⟩

theorem startAndSplit_primary_balanced (state : State) (forbidden : Finset PieceId)
    (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (hwidth : 0 < row.W) (horder : row.W ≤ longSide) (haspect : longSide ≤ 2 * row.W)
    (hsmall : row.H ≤ row.W / 2) :
    ((startAndSplit state forbidden row longSide hfit x y swapped theta ht₀ ht₁).rectangles .primary).Balanced := by
  rw [startAndSplit_primary_rectangle, Rectangle.map_balanced]
  exact Reservoir.strip_preserves_aspect_ratio hwidth horder haspect row.height_pos.le hsmall

end MainRowOperation

namespace RowOperation

theorem startAndSplit_keeps_primary {state : State} (htracked : state.SourceTracked)
    (hprimary : PieceId.primary ∈ state.active) (forbidden : Finset PieceId)
    (parent : PieceId) (hparent : parent.IsJob) (row : PrescribedRow)
    (x y : ℝ) (swapped : Bool) (theta : ℝ) (ht₀ : 0 ≤ theta) (ht₁ : theta ≤ 1)
    (hunused : ∀ j < row.demand, PieceId.tile (row.indices j) ∉ state.active) :
    PieceId.primary ∈ (startAndSplit state forbidden parent row x y swapped theta ht₀ ht₁).active ∧
      (startAndSplit state forbidden parent row x y swapped theta ht₀ ht₁).rectangles .primary =
        state.rectangles .primary := by
  have hne : PieceId.primary ≠ parent := by
    intro heq
    subst parent
    exact hparent
  constructor
  · rw [startAndSplit, splitPlacedTerminal_active_iff]
    apply Or.inl
    refine ⟨?_, by simp⟩
    rw [startAvoiding, start, State.refineFamily_active_iff]
    exact Or.inl ⟨hprimary, hne⟩
  · exact startAndSplit_old_rectangle htracked forbidden parent row x y swapped theta ht₀ ht₁ hunused hprimary hne

end RowOperation

namespace State

theorem initial_primary_balanced (side : ℝ) (hs : 0 < side) :
    ((initial side hs.le).rectangles .primary).Balanced := by
  simp only [initial, Rectangle.Balanced, Rectangle.shortSide, Rectangle.longSide, min_self, max_self]
  exact ⟨hs, by linarith⟩

end State

/-- A uniform large-index threshold makes every permitted main strip at
most half the shorter primary side. The threshold is independent of marks. -/
theorem eventually_main_strip_small {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, ∀ W H : ℝ,
      a * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ W → H ≤ (3 / 2 : ℝ) / N → H ≤ W / 2 := by
  have ht := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp tendsto_natCast_atTop_atTop
  have hsmall := ht.eventually_lt_const (show 0 < a / 3 by positivity)
  filter_upwards [hsmall, eventually_ge_atTop 1] with N hN hpositive
  dsimp only [Function.comp_def] at hN
  intro W H hW hH
  have hnpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpower : ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / (N : ℝ) := by
    rw [← Real.rpow_mul_natCast hnpos.le]
    norm_num [Real.rpow_neg_one]
  have hp : 0 < (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hnpos _
  have hmul := mul_lt_mul_of_pos_right hN hp
  have hnorm : (3 / 2 : ℝ) / N = (3 / 2 : ℝ) * (1 / (N : ℝ)) := by ring
  rw [hnorm, ← hpower] at hH
  nlinarith

end

end TailPacking.PackingState
