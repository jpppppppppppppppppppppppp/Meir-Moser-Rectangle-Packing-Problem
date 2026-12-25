import ProofFormalization.RuntimePrincipalProbability
import ProofFormalization.RuntimeClosing

/-!
# Equal-area packing of sufficiently late reciprocal-rectangle tails

These are unconditional existence theorems. All geometric, probabilistic,
termination, and compactness premises of the closing argument are discharged
by the actual construction proved in this project.
-/

namespace TailPacking

/-- Theorem 1.1 of the supplied manuscript: every sufficiently late tail
packs into its equal-area square, with zero uncovered Lebesgue area. -/
theorem original_tail_packing : OriginalTailPackingStatement := by
  obtain ⟨threshold, _, hprincipal⟩ :=
    RuntimePrincipal.eventually_reduced_principal_tail (1 / 10) (by norm_num) (by norm_num)
  exact RuntimeObstructions.original_target_of_reduced_principal_tail
    4 RuntimePrincipal.principalRate (by norm_num)
    RuntimePrincipal.principalRate_pos threshold hprincipal

/-- The same result in geometric language: containment, pairwise disjoint
interiors, and zero measure of the uncovered part of the square. -/
theorem geometric_tail_packing : GeometricTailPackingStatement :=
  original_target_iff_geometric.mp original_tail_packing

/-- The equivalent finite-prefix existence statement, for every finite
endpoint and with one origin threshold independent of that endpoint. -/
theorem finite_tail_packing : FiniteTailPackingStatement :=
  original_target_iff_finite_prefixes.mp original_tail_packing

end TailPacking
