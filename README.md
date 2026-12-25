# Reciprocal Tail Packing in Lean

A Lean 4 formalization of **equal-area square packings for sufficiently late
tails of reciprocal rectangles**, with English documentation and a reproducible
verification harness.

## The theorem

There exists an integer $m_0 \ge 1$ such that, for every integer $m \ge m_0$,
all rectangles

$$
R_n = [0,1/n] \times [0,1/(n+1)], \qquad n \ge m,
$$

can be translated and rotated by right angles into the square
$[0,m^{-1/2}]^2$, with pairwise disjoint interiors and zero uncovered
two-dimensional Lebesgue measure. Boundary contact is allowed. The areas match
exactly:

$$
\sum_{n=m}^{\infty}\frac{1}{n(n+1)}=\frac{1}{m}.
$$

The threshold is not given numerically. This result concerns sufficiently late
tails; **it does not establish the original Meir–Moser unit-square problem
starting at $n=1$**.

The three unconditional declarations in
[MainTheorem.lean](proof_formalization/ProofFormalization/MainTheorem.lean) are:

| Lean declaration | Conclusion |
| --- | --- |
| `TailPacking.original_tail_packing` | An infinite packing with zero uncovered area |
| `TailPacking.geometric_tail_packing` | The equivalent statement using containment and disjoint interiors |
| `TailPacking.finite_tail_packing` | Every finite prefix packs, with one threshold independent of its endpoint |

Their exact types are defined in
[Target.lean](proof_formalization/ProofFormalization/Target.lean).

## Build and verify

Use a Linux environment with Bash, Git, Python 3.10 or later, and
[elan](https://github.com/leanprover/elan), the Lean version manager. The project
pins Lean **4.28.0** and Mathlib commit
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`; keep the committed dependency manifest.

From the repository root:

```bash
export PATH="$HOME/.elan/bin:$PATH"
cd proof_formalization
lake exe cache get
lake build
```

For the full verification, including direct checking of every proof module,
the three exact target types, and the axioms of every public theorem:

```bash
./verify.sh
```

A successful full run ends with both:

```text
COMPLETE-TARGET VERIFICATION: PASS
RUN EXIT STATUS: 0
```

The full check is substantially slower than an incremental build. The recorded
September 2026 run took about 76 minutes; runtime depends on the machine and
available caches. Installation, focused checks, and troubleshooting are in the
[formalization guide](proof_formalization/README.md).

## Reading the project

| Path | Purpose |
| --- | --- |
| [proof_formalization/](proof_formalization/) | The Lean library, pinned dependencies, and verification scripts |
| [Proof guide](proof_formalization/docs/ProofGuide.md) | Definitions, proof structure, and a module reading order |
| [Verification guide](proof_formalization/docs/VerificationHarness.md) | What is checked, generated outputs, and trust assumptions |
| [Documentation index](proof_formalization/docs/README.md) | The current English formalization guides |
| [.github/workflows/lean.yml](.github/workflows/lean.yml) | Automated proof verification |

The formalization contains 205 implementation modules and 2,271 public theorems
at this revision. The audit permits only `propext`, `Classical.choice`, and
`Quot.sound`; it rejects unfinished proofs and additional axioms.
See the [repository preparation checks](docs/VALIDATION.md) for the checks rerun
when preparing this repository. Current source and fresh verification output
are the basis for assessing the formal proof.

The published repository contains the formalization and the files needed to
understand and verify it. Research drafts, experiments, manuscript files,
historical development notes, generated audits, and logs are excluded.

## Contributing and publishing

See [CONTRIBUTING.md](CONTRIBUTING.md) for the validation expected after changes,
and [the publishing guide](docs/PUBLISHING.md) for the repository name, GitHub
description, and first-push commands. GitHub Actions runs the full verification
for proof changes and provides downloadable verification artifacts.
