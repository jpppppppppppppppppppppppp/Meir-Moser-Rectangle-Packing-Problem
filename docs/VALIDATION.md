# Repository preparation checks

The repository was prepared for publication on December 25, 2026. The
mathematical implementation, dependency pins, and verification scripts were
preserved. Changes concern documentation, publication scope, ignore rules,
and GitHub Actions configuration.

## Checks rerun locally

| Check | Result |
| --- | --- |
| `lake build` | Passed; 8,232 jobs, including cached dependencies |
| Direct check of `ProofFormalization/MainTheorem.lean` | Passed |
| Three exact unconditional target examples | Passed |
| Axiom reports for all three main theorems | Only `propext`, `Classical.choice`, `Quot.sound` |
| Audit preflight | Passed; 205 implementation modules and 2,271 public theorems |
| Dependency inspection | Passed; installed clean checkouts match pinned revisions |
| `python3 scripts/test_audit_support.py` | All 12 tests passed |
| `bash -n verify.sh` | Passed |
| Workflow YAML parsing and trigger checks | Passed |
| English documentation and publication-relative links | Passed |
| Source-only export: audit generation and preflight | Passed without historical audit files |
| Original proof/configuration/script byte comparison | Passed for all 212 published input files |

The main-target check imported the library and compiled these examples:

```lean
example : TailPacking.OriginalTailPackingStatement :=
  TailPacking.original_tail_packing
example : TailPacking.GeometricTailPackingStatement :=
  TailPacking.geometric_tail_packing
example : TailPacking.FiniteTailPackingStatement :=
  TailPacking.finite_tail_packing
```

It also ran `#print axioms` for each of the three declarations. The harness
preflight scanned implementation source and checked coverage. All published
implementation modules and verification scripts retain their original content.

## Scope of this validation

This preparation did **not** complete a new `./verify.sh` run. A fresh full-type
and axiom audit was started but stopped before completion; its partial output
is not treated as a successful audit. The exact main-target checks and the
completed checks listed above are the evidence for this preparation.

Before the repository was rebuilt, the local records described a full successful
run on September 12, 2026, taking approximately 76 minutes. Historical logs and
research files were moved outside this repository, and the previous Git history
was deleted. Run
`./verify.sh` to obtain fresh full verification evidence for a checkout.

The repository was subsequently reinitialized with a single initial commit.
Its tracked files contain only Lean sources, fixed dependency configurations,
verification scripts, English guides, ignore rules, and the CI workflow.

GitHub Actions has been configured but has not yet been run on GitHub. A fresh
network installation and a complete rebuild without local dependency caches
were not performed during this documentation and packaging task.
