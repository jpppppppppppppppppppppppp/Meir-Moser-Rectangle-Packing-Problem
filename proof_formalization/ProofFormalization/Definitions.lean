import Mathlib

/-!
# Coordinate definitions for the tail-packing statement

The two Boolean orientations permit translations and quarter-turn rotations.
Containment and separation use non-strict inequalities: boundaries may touch.
The original theorem always assumes a positive first index; division by zero in
Lean is total, so that positivity must remain visible in the target theorem.
-/

namespace TailPacking

abbrev Placement := ℝ × ℝ × Bool

noncomputable def tileWidth (n : ℕ) (rotated : Bool) : ℝ :=
  if rotated then 1 / ((n + 1 : ℕ) : ℝ) else 1 / (n : ℝ)

noncomputable def tileHeight (n : ℕ) (rotated : Bool) : ℝ :=
  if rotated then 1 / (n : ℝ) else 1 / ((n + 1 : ℕ) : ℝ)

def Fits (s : ℝ) (n : ℕ) (p : Placement) : Prop :=
  0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧
    p.1 + tileWidth n p.2.2 ≤ s ∧ p.2.1 + tileHeight n p.2.2 ≤ s

def Separated (i j : ℕ) (p q : Placement) : Prop :=
  p.1 + tileWidth i p.2.2 ≤ q.1 ∨
  q.1 + tileWidth j q.2.2 ≤ p.1 ∨
  p.2.1 + tileHeight i p.2.2 ≤ q.2.1 ∨
  q.2.1 + tileHeight j q.2.2 ≤ p.2.1

def IsPacking (m : ℕ) (s : ℝ) (f : ℕ → Placement) : Prop :=
  (∀ n, m ≤ n → Fits s n (f n)) ∧
  ∀ i, m ≤ i → ∀ j, m ≤ j → i ≠ j → Separated i j (f i) (f j)

def FinitePacking (m L : ℕ) (s : ℝ) (f : ℕ → Placement) : Prop :=
  (∀ n, m ≤ n → n ≤ L → Fits s n (f n)) ∧
  ∀ i, m ≤ i → i ≤ L → ∀ j, m ≤ j → j ≤ L → i ≠ j →
    Separated i j (f i) (f j)

theorem tileWidth_nonneg (n : ℕ) (rotated : Bool) : 0 ≤ tileWidth n rotated := by
  unfold tileWidth
  split <;> positivity

theorem tileHeight_nonneg (n : ℕ) (rotated : Bool) : 0 ≤ tileHeight n rotated := by
  unfold tileHeight
  split <;> positivity

theorem tileWidth_pos {n : ℕ} (hn : 0 < n) (rotated : Bool) :
    0 < tileWidth n rotated := by
  unfold tileWidth
  split <;> positivity

theorem tileHeight_pos {n : ℕ} (hn : 0 < n) (rotated : Bool) :
    0 < tileHeight n rotated := by
  unfold tileHeight
  split <;> positivity

theorem Fits.x_mem_Icc {s : ℝ} {n : ℕ} {p : Placement} (h : Fits s n p) :
    p.1 ∈ Set.Icc 0 s := by
  exact ⟨h.1, le_trans (le_add_of_nonneg_right (tileWidth_nonneg n p.2.2)) h.2.2.1⟩

theorem Fits.y_mem_Icc {s : ℝ} {n : ℕ} {p : Placement} (h : Fits s n p) :
    p.2.1 ∈ Set.Icc 0 s := by
  exact ⟨h.2.1, le_trans (le_add_of_nonneg_right (tileHeight_nonneg n p.2.2)) h.2.2.2⟩

end TailPacking
