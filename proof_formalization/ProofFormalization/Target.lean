import ProofFormalization.Compactness
import ProofFormalization.Regions

/-!
# Exact target statements and their proved equivalences

`OriginalTailPackingStatement` is a proposition DEFINITION, not a proof.
The unconditional existence theorems are supplied in `MainTheorem.lean`.

The equivalences below machine-check the coordinate representation and the
finite-prefix/area closing steps. The randomized construction supplies the
finite packings through the runtime and probability modules.
-/

namespace TailPacking

open Set MeasureTheory

/-- The precise statement of Theorem 1.1 of the latest English manuscript.
This `def` names the mathematical target; it is not an axiom. -/
def OriginalTailPackingStatement : Prop :=
  ∃ m₀ : ℕ, 1 ≤ m₀ ∧
    ∀ m : ℕ, m₀ ≤ m →
      ∃ f : ℕ → Placement,
        IsPacking m (tailSide m) f ∧
        volume (squareSet (tailSide m) \ coveredTail m f) = 0

/-- The same target expressed directly as subsets of the Euclidean plane. -/
def GeometricTailPackingStatement : Prop :=
  ∃ m₀ : ℕ, 1 ≤ m₀ ∧
    ∀ m : ℕ, m₀ ≤ m →
      ∃ f : ℕ → Placement,
        (∀ n : ℕ, m ≤ n → rectangleSet n (f n) ⊆ squareSet (tailSide m)) ∧
        (∀ i : ℕ, m ≤ i → ∀ j : ℕ, m ≤ j → i ≠ j →
          Disjoint (interior (rectangleSet i (f i)))
            (interior (rectangleSet j (f j)))) ∧
        volume (squareSet (tailSide m) \ coveredTail m f) = 0

/-- The finite-prefix existence statement supplied by the random construction.
This proposition is not assumed by any global instance. -/
def FiniteTailPackingStatement : Prop :=
  ∃ m₀ : ℕ, 1 ≤ m₀ ∧
    ∀ m : ℕ, m₀ ≤ m →
      ∀ L : ℕ, m ≤ L →
        ∃ f : ℕ → Placement, FinitePacking m L (tailSide m) f

theorem original_target_iff_geometric :
    OriginalTailPackingStatement ↔ GeometricTailPackingStatement := by
  constructor
  · rintro ⟨m₀, hm₀, h⟩
    refine ⟨m₀, hm₀, ?_⟩
    intro m hm
    obtain ⟨f, hf, harea⟩ := h m hm
    obtain ⟨hcontain, hdisjoint⟩ :=
      (isPacking_iff_geometric m (hm₀.trans hm) (tailSide m) f).mp hf
    exact ⟨f, hcontain, hdisjoint, harea⟩
  · rintro ⟨m₀, hm₀, h⟩
    refine ⟨m₀, hm₀, ?_⟩
    intro m hm
    obtain ⟨f, hcontain, hdisjoint, harea⟩ := h m hm
    refine ⟨f, ?_, harea⟩
    exact (isPacking_iff_geometric m (hm₀.trans hm) (tailSide m) f).mpr
      ⟨hcontain, hdisjoint⟩

/-- The finite-prefix formulation is equivalent to the original target. -/
theorem original_target_iff_finite_prefixes :
    OriginalTailPackingStatement ↔ FiniteTailPackingStatement := by
  constructor
  · rintro ⟨m₀, hm₀, h⟩
    refine ⟨m₀, hm₀, ?_⟩
    intro m hm L _
    obtain ⟨f, hf, _⟩ := h m hm
    exact ⟨f, hf.finite_prefix L⟩
  · rintro ⟨m₀, hm₀, h⟩
    refine ⟨m₀, hm₀, ?_⟩
    intro m hm
    obtain ⟨f, hf⟩ := packing_of_finite_prefixes m (tailSide m)
      (tailSide_nonneg m) (h m hm)
    exact ⟨f, hf, hf.uncovered_volume_zero (hm₀.trans hm)⟩

end TailPacking
