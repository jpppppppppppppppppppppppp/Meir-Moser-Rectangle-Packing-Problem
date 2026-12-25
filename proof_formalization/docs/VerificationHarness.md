# Verification harness

The canonical acceptance command is `./verify.sh`, run from
`proof_formalization/`. It always requires the complete target. The optional
`--require-complete` flag has the same behavior as the default command.

The harness combines Lean compilation with source coverage, exact target-type
checks, dependency checks, and validation of fresh type and axiom reports.
The Python code is bookkeeping around Lean; it is not a separate proof kernel.

## Acceptance contract

A successful run performs all of the following:

1. Requires `MainTheorem.lean` to declare all three public target theorems.
2. Enumerates every implementation module and checks that the root library
   explicitly imports it.
3. Generates a new theorem inventory and audit source with a unique run ID.
4. Scans proof sources for unfinished proofs and prohibited declarations or
   proof-bypass mechanisms, ignoring comments and explanatory string literals.
5. Checks that installed dependency revisions match the committed manifest and
   that tracked dependency sources are unmodified.
6. Takes a SHA-256 snapshot of proof sources, configuration, generated audit
   inputs, and verification scripts.
7. Runs `lake build`, directly checks `MainTheorem.lean`, and separately checks
   the root module and every other implementation module.
8. Directly compiles the generated audit and validates its current-run output.
9. Repeats the source, hash, and dependency checks before reporting success.

The full run must exit zero and print:

```text
COMPLETE-TARGET VERIFICATION: PASS
RUN EXIT STATUS: 0
```

A nonzero exit means that run did not establish completion, even if a previous
run passed. The verifier does not read `STATUS.json` as evidence and does not
update it automatically.

## Exact unconditional targets

The generated audit includes real Lean checks of the following form:

```lean
example : TailPacking.OriginalTailPackingStatement :=
  TailPacking.original_tail_packing

example : TailPacking.GeometricTailPackingStatement :=
  TailPacking.geometric_tail_packing

example : TailPacking.FiniteTailPackingStatement :=
  TailPacking.finite_tail_packing
```

A declaration that still requires a mathematical hypothesis cannot be used
as one of these unconditional proofs. The harness also prints the complete
target definitions and the complete types of all public theorems.

## Axiom policy and coverage

Each public theorem must have exactly one complete-type block and one axiom
report in the current audit. The only permitted axioms are:

- `propext`
- `Classical.choice`
- `Quot.sound`

Private helper proofs are compiled and source-scanned. Their axiom dependencies
are included transitively when a public theorem uses them. At this revision,
the audit covers 205 implementation modules and 2,271 public theorems.

Historical development audits under `checks/*.lean` are excluded from the
published repository. They are not inputs to the current final audit, and
their old logs do not satisfy it.

## Generated files and Git policy

| Generated path | Purpose |
| --- | --- |
| `ProofFormalization/Audit.lean` | Current exact-type checks and theorem reports |
| `audit_theorems.json` | Current public theorem inventory |
| `verification.log` | Accumulated human-readable run output |
| `checks/final-runs/<RUN_ID>-<SUFFIX>/run.log` | One run's full output |
| `checks/final-runs/<RUN_ID>-<SUFFIX>/audit-output.log` | The only audit transcript accepted for that run |
| `checks/final-runs/<RUN_ID>-<SUFFIX>/proof-files.txt` | Direct-check file inventory |
| `checks/final-runs/<RUN_ID>-<SUFFIX>/source-before.json` | Initial source hashes |
| `checks/final-runs/<RUN_ID>-<SUFFIX>/source-after.json` | Final source hashes |

These files are ignored by Git. The verifier recreates them from a fresh
checkout, so no old audit output is needed to build or verify the project.
GitHub Actions uploads verification artifacts separately from the source tree.

The validator reads only the current run's audit transcript, requires matching
begin/end run markers, and rejects missing or duplicate reports. It never
fills missing reports from the accumulated log or an earlier successful run.

## Harness tests

After building the library, run:

```bash
python3 scripts/test_audit_support.py
```

The 12 tests include stale-run rejection, missing and duplicate reports,
unexpected axioms, missing type output, omitted modules, absent main theorems,
source changes, comment/string parsing, and a real Lean negative test. That
negative test deliberately checks a conditional theorem against an
unconditional target and expects Lean to reject it.

## Interpretation and provenance

The [repository preparation record](../../docs/VALIDATION.md) describes checks
rerun while preparing the GitHub repository. Earlier local logs and status
files are excluded from publication and are not needed to reproduce the proof.

Lean acceptance verifies the formal propositions. Matching those propositions
to the intended mathematics still requires reading their definitions and the
mathematical statement; see the [proof guide](ProofGuide.md). Neither a passing test suite nor
a prose status label replaces checking the mathematical declarations.
