# Lean formalization: reciprocal-rectangle tail packing

This directory is a self-contained Lake project proving that every sufficiently
late tail of rectangles with side lengths `1/n` and `1/(n+1)` packs into its
equal-area square. See the [repository README](../README.md) for the mathematical
statement and scope.

The unconditional theorems are in
[MainTheorem.lean](ProofFormalization/MainTheorem.lean). Their exact propositions
are in [Target.lean](ProofFormalization/Target.lean), and their geometric
interpretation starts in [Definitions.lean](ProofFormalization/Definitions.lean)
and [Regions.lean](ProofFormalization/Regions.lean).

## Requirements and pinned versions

The verification scripts use Bash, Git, and Python 3.10 or later. Python is used
only for audit bookkeeping and tests; it requires no third-party packages.
The recorded reference environment is Ubuntu 22.04 on x86-64. The complete
workflow has not been validated on macOS or native Windows; Windows users can
use a Linux environment such as WSL.

| File | Purpose |
| --- | --- |
| [lean-toolchain](lean-toolchain) | Pins `leanprover/lean4:v4.28.0` |
| [lakefile.toml](lakefile.toml) | Defines the library, sets `autoImplicit = false`, and pins Mathlib |
| [lake-manifest.json](lake-manifest.json) | Pins all resolved Git dependencies |

Mathlib is pinned to `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.
Use the committed manifest; do not run `lake update` for routine verification.

## First build

If elan is not installed, use the
[official elan installer](https://github.com/leanprover/elan#installation).
For a user-local installation on Linux:

```bash
curl -fsSL https://elan.lean-lang.org/elan-init.sh -o /tmp/lean-elan-init.sh
sh /tmp/lean-elan-init.sh -y --default-toolchain none --no-modify-path
export PATH="$HOME/.elan/bin:$PATH"
```

Then, from the repository root:

```bash
cd proof_formalization
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get
lake build
```

Elan selects the toolchain from `lean-toolchain`. Lake resolves dependencies
using `lake-manifest.json`; the cache command downloads matching precompiled
Mathlib artifacts. Initial setup requires network access and several gigabytes
of disk space. The local reference `.lake/` directory occupied approximately
8 GB. Neither that directory nor the Lean toolchain belongs in Git.

## Full verification

From this directory, run:

```bash
./verify.sh
```

The script generates its own audit files, builds the library, directly checks
each implementation module, checks all three exact unconditional targets, and
validates the current run's complete type and axiom reports. It also checks
dependency revisions and compares source hashes before and after the run.

Success requires exit code zero and the following output:

```text
COMPLETE-TARGET VERIFICATION: PASS
RUN EXIT STATUS: 0
```

`./verify.sh --require-complete` is an equivalent spelling. There is no mode in
which incomplete target proofs count as a successful full verification.

Each run writes `verification.log` and a fresh directory under
`checks/final-runs/`. The generated `ProofFormalization/Audit.lean` and
`audit_theorems.json` are intentionally ignored by Git. A fresh checkout does
not need copies from an earlier run. See the
[verification guide](docs/VerificationHarness.md) for the complete contract.

## Focused development checks

To rebuild and check the main theorem:

```bash
lake build
lake env lean ProofFormalization/MainTheorem.lean
```

To generate and check a fresh full theorem audit after a successful build:

```bash
python3 scripts/audit_support.py generate --run-id local_audit_001
python3 scripts/audit_support.py preflight --run-id local_audit_001
lake env lean ProofFormalization/Audit.lean > audit-output.log 2>&1
python3 scripts/audit_support.py validate audit-output.log --run-id local_audit_001
```

Run these commands in order and stop if any command fails. Use a new run
identifier for a new audit. This shorter sequence does not perform the full
script's separate direct check of every module or its before/after hash checks.

To test the verification infrastructure:

```bash
python3 scripts/test_audit_support.py
```

The tests include an intentional Lean rejection: a theorem with a remaining
mathematical hypothesis must not be accepted as an unconditional target.
Its expected type-error output is part of a passing negative test.

## Documentation and repository scope

- [Proof guide](docs/ProofGuide.md): the mathematical representation and proof chain.
- [Documentation index](docs/README.md): current English guides.
- [Repository preparation checks](../docs/VALIDATION.md): the validation performed
  while preparing this source tree for publication.

Only the formalization, dependency pins, verification scripts, and current
English guides are published. Manuscripts, reference snapshots, old status
files, development audits, and historical notes are excluded by `.gitignore`.

The final Lean statements define what is proved. The checks use Lean's kernel
and standard axioms; they are not a second, independent kernel implementation.

## Troubleshooting

- **`lake: command not found`:** add `$HOME/.elan/bin` to `PATH`.
- **Missing imports or compiled dependencies:** run `lake exe cache get` from
  this directory, then `lake build`.
- **Missing generated audit:** run `./verify.sh`, or generate the audit using
  the focused commands above before invoking Lean on `Audit.lean`.
- **Dependency mismatch:** inspect `python3 scripts/audit_support.py dependencies`.
  Reproduce in a fresh checkout with the committed pins; do not update the
  manifest merely to suppress the failure.
- **Long runtime:** a full run checks modules individually after the library
  build. The earlier recorded full run took about 76 minutes. Local warnings
  about unused tactics or simplifications are distinct from build failures.
