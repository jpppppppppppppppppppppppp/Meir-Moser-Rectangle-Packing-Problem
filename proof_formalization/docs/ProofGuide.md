# Guide to the formal proof

The target is an existence theorem for every sufficiently late tail of the
rectangles with side lengths `1/n` and `1/(n+1)`. The square has side
`1 / Real.sqrt m`, exactly matching the total tail area `1/m`.
The proof does not supply a numerical starting threshold.

## Start with the statement

Read these files before the construction:

| File | What to inspect |
| --- | --- |
| [Definitions.lean](../ProofFormalization/Definitions.lean) | Placements, two orientations, containment, and separation |
| [Area.lean](../ProofFormalization/Area.lean) | Tail area and the prescribed square side |
| [Regions.lean](../ProofFormalization/Regions.lean) | The connection to subsets of the plane and Lebesgue measure |
| [Target.lean](../ProofFormalization/Target.lean) | The three precise propositions and their equivalences |
| [MainTheorem.lean](../ProofFormalization/MainTheorem.lean) | The final unconditional proofs |

`Placement` contains two real coordinates and a Boolean orientation. Changing
the orientation swaps the two prescribed side lengths. `Fits` expresses
containment by coordinate inequalities. `Separated` uses non-strict
inequalities, so rectangles may share edges or corners.

`IsPacking m s f` constrains every index `n >= m`. `FinitePacking m L s f`
includes both endpoints: `m <= n <= L`. Values of `f` outside those ranges do
not contribute additional rectangles to the packing claim.

`OriginalTailPackingStatement` requires a single threshold `m₀ >= 1`, then a
packing for every `m >= m₀`, with zero measure of the uncovered part of the
square. The positivity condition keeps all required rectangle indices away
from zero. `GeometricTailPackingStatement` expresses the same claim directly
with containment and disjoint interiors.

## Proof structure

The proof combines finite randomized constructions with compactness. The
construction is formalized as a process with geometric state, registered jobs,
reservations, random quotas, and queries that reveal labels as needed.

1. **Reduce to finite prefixes.**
   [Compactness.lean](../ProofFormalization/Compactness.lean) proves that packings
   of every finite prefix in the same square yield an infinite packing.
   [Regions.lean](../ProofFormalization/Regions.lean) supplies zero uncovered
   area using the exact total area. These steps are combined in `Target.lean`.
2. **Build valid geometric states.**
   [PackingState.lean](../ProofFormalization/PackingState.lean),
   [RowPacking.lean](../ProofFormalization/RowPacking.lean), and the row and
   endpoint transaction modules formalize the placement of rectangles and the
   decomposition of remaining gaps. Area accounting is linked to those actual
   regions.
3. **Assign future indices using random quotas and permutations.**
   [Quotas.lean](../ProofFormalization/Quotas.lean) develops the quota rounding.
   [AdaptiveQueries.lean](../ProofFormalization/AdaptiveQueries.lean) and the
   sampling and measurability modules describe the information revealed by the
   process. The construction does not assume that adaptive choices are
   independent of previously revealed data.
4. **Control loads and failures.**
   [MartingaleBounds.lean](../ProofFormalization/MartingaleBounds.lean), the fixed
   and partial pool modules, and the runtime probability modules supply the
   concentration estimates for actual execution. Endpoint, bin-capacity, and
   principal-load obstructions are handled separately.
5. **Obtain a successful finite run.**
   [RuntimeInvariant.lean](../ProofFormalization/RuntimeInvariant.lean),
   [RuntimeTermination.lean](../ProofFormalization/RuntimeTermination.lean), and
   [RuntimeFinitePacking.lean](../ProofFormalization/RuntimeFinitePacking.lean)
   connect successful execution to a real finite packing.
   [RuntimeUnionBound.lean](../ProofFormalization/RuntimeUnionBound.lean) bounds
   the total failure probability by summable tails, uniformly in the finite
   horizon.
6. **Discharge the final probability input and close the theorem.**
   [RuntimePrincipalProbability.lean](../ProofFormalization/RuntimePrincipalProbability.lean)
   proves the remaining principal-load estimate.
   [RuntimeClosing.lean](../ProofFormalization/RuntimeClosing.lean) combines the
   bounds, chooses a threshold where failure probability is below one, extracts
   a good sample for every finite horizon, and invokes the finite-to-infinite
   equivalence. `MainTheorem.lean` supplies the probability estimate to this
   closing theorem and derives the three unconditional results.

The finite packings need not extend one another. Compactness supplies a
compatible infinite placement in the fixed container. The good random sample
may depend on the finite horizon; the threshold does not.

## Follow the final dependency chain

The important distinction in the closing files is between a reusable
conditional theorem and the final result:

| Declaration | Role |
| --- | --- |
| `TailPacking.RuntimePrincipal.eventually_reduced_principal_tail` | Proves the actual principal obstruction tail estimate |
| `TailPacking.RuntimeObstructions.original_target_of_reduced_principal_tail` | Converts that estimate, together with the other proved components, into the target |
| `TailPacking.original_tail_packing` | Supplies the estimate and obtains the unconditional infinite packing |
| `TailPacking.original_target_iff_geometric` | Converts to the geometric formulation |
| `TailPacking.original_target_iff_finite_prefixes` | Relates the infinite result and finite-prefix formulation |

An intermediate theorem's explicit hypotheses should not be mistaken for
unproved global assumptions. Conversely, a successful check of an isolated
conditional lemma does not establish the final theorem. The generated audit
checks that each final declaration itself inhabits its exact unconditional
target type.

## What the verification establishes

Lean checks the formal statements using the pinned Lean and Mathlib versions.
The project audits public theorem dependencies and permits only `propext`,
`Classical.choice`, and `Quot.sound`. It also scans source and checks module
coverage. See [VerificationHarness.md](VerificationHarness.md).

Human review is still needed to assess the correspondence between the target
definitions and the intended mathematics. In particular, inspect the range of
indices, the exact container size, permitted orientations, boundary contact,
and the zero-area conclusion. The source files above expose these choices
directly. The repository's published scope is the formal proof and its English
guides; research manuscripts and development notes are not included.
