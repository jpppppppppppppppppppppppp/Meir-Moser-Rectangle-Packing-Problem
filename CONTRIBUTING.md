# Contributing

Keep the theorem statement precise: every sufficiently late tail is packed into
its exact equal-area square, translations and right-angle rotations are allowed,
interiors are disjoint, and uncovered area is zero. The project does not claim
the case `m = 1` or a numerical threshold.

## Changes to Lean proofs

Work in `proof_formalization/`. Retain the committed toolchain and dependency
pins unless a dependency upgrade is the explicit purpose of the change.

1. Add new implementation modules to `ProofFormalization.lean` so the default
   library build and the coverage check include them.
2. Run `lake build` and directly check the affected module with
   `lake env lean ProofFormalization/ModuleName.lean`.
3. Run `./verify.sh` before presenting a proof change as fully verified.
4. Include the command, exit status, and relevant run artifact in your pull
   request. An earlier successful run is not evidence for a modified proof.

Do not add `sorry`, `admit`, custom axioms, or mechanisms bypassing the intended
proof checks. The verification harness enforces its own source and axiom policy.

## Changes to verification scripts

Run `python3 scripts/test_audit_support.py` from `proof_formalization/` after a
successful library build. Preserve the negative checks that reject stale logs,
missing coverage, unexpected axioms, and conditional target declarations.
Run the full verifier for changes to its acceptance behavior.

`ProofFormalization/Audit.lean`, `audit_theorems.json`, logs, and
`checks/final-runs/` are generated locally. Change their generator rather than
editing or committing its output.

## Documentation and repository scope

Write current public-facing documentation in English and use relative links.
Keep the published tree focused on the Lean formalization and its verification.
Research drafts, manuscripts, experimental programs and results, and historical
development notes are excluded by `.gitignore`. Do not force-add these files.

For documentation-only changes, check links and examples; a complete Lean
recheck is only needed when the mathematical sources, dependency pins, or
verification behavior change.
