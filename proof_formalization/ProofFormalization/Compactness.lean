import ProofFormalization.Definitions

/-!
# The finite-prefix compactness argument

This is Lemma 13.1 of the supplied paper.  Instead of choosing a diagonal
subsequence explicitly, we use the equivalent nested-intersection form of
compactness on the countable product of bounded coordinate-orientation spaces.
This module proves the compactness implication only; it does not assert that
the finite packings needed as its hypothesis have been constructed.
-/

namespace TailPacking

open Set

private abbrev BoundedPlacement (s : ℝ) := Icc (0 : ℝ) s × Icc (0 : ℝ) s × Bool

private def forgetBounds {s : ℝ} (p : BoundedPlacement s) : Placement :=
  (p.1.1, p.2.1.1, p.2.2)

private theorem continuous_forgetBounds (s : ℝ) :
    Continuous (forgetBounds : BoundedPlacement s → Placement) := by
  unfold forgetBounds
  fun_prop

theorem continuous_tileWidth (n : ℕ) : Continuous (tileWidth n) :=
  continuous_of_discreteTopology

theorem continuous_tileHeight (n : ℕ) : Continuous (tileHeight n) :=
  continuous_of_discreteTopology

theorem isClosed_fits (s : ℝ) (n : ℕ) : IsClosed {p : Placement | Fits s n p} := by
  have hw : Continuous (fun p : Placement => p.1 + tileWidth n p.2.2) :=
    continuous_fst.add ((continuous_tileWidth n).comp continuous_snd.snd)
  have hh : Continuous (fun p : Placement => p.2.1 + tileHeight n p.2.2) :=
    continuous_snd.fst.add ((continuous_tileHeight n).comp continuous_snd.snd)
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd.fst).inter
      ((isClosed_le hw continuous_const).inter (isClosed_le hh continuous_const)))

theorem isClosed_separated (i j : ℕ) :
    IsClosed {p : Placement × Placement | Separated i j p.1 p.2} := by
  have hx : Continuous (fun p : Placement × Placement =>
      p.1.1 + tileWidth i p.1.2.2) :=
    continuous_fst.fst.add ((continuous_tileWidth i).comp continuous_fst.snd.snd)
  have hx' : Continuous (fun p : Placement × Placement =>
      p.2.1 + tileWidth j p.2.2.2) :=
    continuous_snd.fst.add ((continuous_tileWidth j).comp continuous_snd.snd.snd)
  have hy : Continuous (fun p : Placement × Placement =>
      p.1.2.1 + tileHeight i p.1.2.2) :=
    continuous_fst.snd.fst.add ((continuous_tileHeight i).comp continuous_fst.snd.snd)
  have hy' : Continuous (fun p : Placement × Placement =>
      p.2.2.1 + tileHeight j p.2.2.2) :=
    continuous_snd.snd.fst.add ((continuous_tileHeight j).comp continuous_snd.snd.snd)
  exact (isClosed_le hx continuous_snd.fst).union
    ((isClosed_le hx' continuous_fst.fst).union
      ((isClosed_le hy continuous_snd.snd.fst).union
        (isClosed_le hy' continuous_fst.snd.fst)))

private def prefixSet (m L : ℕ) (s : ℝ) : Set (ℕ → BoundedPlacement s) :=
  {f | FinitePacking m L s (fun n => forgetBounds (f n))}

private theorem isClosed_prefixSet (m L : ℕ) (s : ℝ) :
    IsClosed (prefixSet m L s) := by
  simp only [prefixSet, FinitePacking, setOf_and, setOf_forall]
  refine (isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_).inter
    (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => ?_)
  · exact (isClosed_fits s n).preimage
      ((continuous_forgetBounds s).comp (continuous_apply n))
  · exact (isClosed_separated i j).preimage
      (((continuous_forgetBounds s).comp (continuous_apply i)).prodMk
        ((continuous_forgetBounds s).comp (continuous_apply j)))

private theorem prefixSet_nonempty (m L : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (hf : ∃ f, FinitePacking m L s f) : (prefixSet m L s).Nonempty := by
  classical
  obtain ⟨f, hf⟩ := hf
  let g : ℕ → BoundedPlacement s := fun n =>
    if h : m ≤ n ∧ n ≤ L then
      (⟨(f n).1, (hf.1 n h.1 h.2).x_mem_Icc⟩,
       ⟨(f n).2.1, (hf.1 n h.1 h.2).y_mem_Icc⟩, (f n).2.2)
    else (⟨0, ⟨le_rfl, hs⟩⟩, ⟨0, ⟨le_rfl, hs⟩⟩, false)
  have hgf (n : ℕ) (hm : m ≤ n) (hL : n ≤ L) : forgetBounds (g n) = f n := by
    simp [g, hm, hL, forgetBounds]
  refine ⟨g, ?_, ?_⟩
  · intro n hm hL
    change Fits s n (forgetBounds (g n))
    rw [hgf n hm hL]
    exact hf.1 n hm hL
  · intro i him hiL j hjm hjL hij
    change Separated i j (forgetBounds (g i)) (forgetBounds (g j))
    rw [hgf i him hiL, hgf j hjm hjL]
    exact hf.2 i him hiL j hjm hjL hij

/-- Lemma 13.1: finite prefixes in one fixed square imply an infinite packing.

The extra displayed condition `0 ≤ s` is the implicit geometric requirement
that the side length of the containing square is nonnegative.  No assumption
about a probability space or the recursive construction enters this theorem.
-/
theorem packing_of_finite_prefixes (m : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (hfinite : ∀ L, m ≤ L → ∃ f, FinitePacking m L s f) :
    ∃ f, IsPacking m s f := by
  letI : CompactSpace (Icc (0 : ℝ) s) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hnonempty (L : ℕ) : (prefixSet m L s).Nonempty := by
    obtain ⟨f, hf⟩ := hfinite (max m L) (le_max_left _ _)
    apply prefixSet_nonempty m L s hs
    refine ⟨f, ?_, ?_⟩
    · intro n hm hL
      exact hf.1 n hm (hL.trans (le_max_right _ _))
    · intro i him hiL j hjm hjL hij
      exact hf.2 i him (hiL.trans (le_max_right _ _)) j hjm
        (hjL.trans (le_max_right _ _)) hij
  have hdecreasing (L : ℕ) : prefixSet m (L + 1) s ⊆ prefixSet m L s := by
    intro f hf
    constructor
    · intro n hm hL
      exact hf.1 n hm (Nat.le_succ_of_le hL)
    · intro i him hiL j hjm hjL hij
      exact hf.2 i him (Nat.le_succ_of_le hiL) j hjm (Nat.le_succ_of_le hjL) hij
  obtain ⟨f, hf⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun L => prefixSet m L s) hdecreasing hnonempty
      ((isClosed_prefixSet m 0 s).isCompact) (fun L => isClosed_prefixSet m L s)
  have hprefix (L : ℕ) : FinitePacking m L s (fun n => forgetBounds (f n)) :=
    (mem_iInter.mp hf) L
  refine ⟨fun n => forgetBounds (f n), ?_, ?_⟩
  · intro n hm
    exact (hprefix n).1 n hm le_rfl
  · intro i him j hjm hij
    exact (hprefix (max i j)).2 i him (le_max_left _ _) j hjm (le_max_right _ _) hij

/-- Restricting an infinite packing to any finite prefix needs no topology. -/
theorem IsPacking.finite_prefix {m : ℕ} {s : ℝ} {f : ℕ → Placement}
    (hf : IsPacking m s f) (L : ℕ) : FinitePacking m L s f := by
  constructor
  · intro n hm _
    exact hf.1 n hm
  · intro i him _ j hjm _ hij
    exact hf.2 i him j hjm hij

/-- The finite-prefix and infinite formulations are equivalent. -/
theorem packing_iff_finite_prefixes (m : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    (∃ f, IsPacking m s f) ↔
      ∀ L, m ≤ L → ∃ f, FinitePacking m L s f := by
  constructor
  · rintro ⟨f, hf⟩ L _
    exact ⟨f, hf.finite_prefix L⟩
  · exact packing_of_finite_prefixes m s hs

end TailPacking
