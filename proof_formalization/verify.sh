#!/usr/bin/env bash
set -euo pipefail

PROJECT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
cd "$PROJECT_DIR"
export PATH="$HOME/.elan/bin:$PATH"
export NO_COLOR=1

if [[ $# -gt 1 ]] || [[ $# -eq 1 && $1 != --require-complete ]]; then
  echo "Usage: ./verify.sh [--require-complete]" >&2
  exit 64
fi
# Completion is always required. The old flag remains an equivalent spelling.
RUN_ID="$(date -u +%Y%m%dT%H%M%SZ)_$$_${RANDOM}"
mkdir -p "$PROJECT_DIR/checks/final-runs"
RUN_DIR="$(mktemp -d "$PROJECT_DIR/checks/final-runs/${RUN_ID}-XXXXXX")"
AUDIT_OUTPUT="$RUN_DIR/audit-output.log"
PROOF_FILES="$RUN_DIR/proof-files.txt"
BEFORE="$RUN_DIR/source-before.json"
AFTER="$RUN_DIR/source-after.json"

# Keep separate current-run files. Append only the human-readable overall log;
# the validator never reads verification.log or an earlier audit transcript.
exec > >(tee -a "$PROJECT_DIR/verification.log" "$RUN_DIR/run.log") 2>&1
finish() {
  local result=$?
  trap - EXIT
  echo "RUN EXIT STATUS: $result"
  date -u "+RUN END UTC: %Y-%m-%dT%H:%M:%SZ"
  echo "CURRENT RUN ARTIFACTS: $RUN_DIR"
  if [[ $result -ne 0 ]]; then
    echo "VERIFICATION FAILED: this run does not establish completion."
  fi
  exit "$result"
}
trap finish EXIT

run() {
  printf '\nCOMMAND:'
  printf ' %q' "$@"
  printf '\n'
  local result=0
  "$@" || result=$?
  echo "COMMAND EXIT STATUS: $result"
  return "$result"
}

capture() {
  local output=$1
  shift
  printf '\nCOMMAND:'
  printf ' %q' "$@"
  printf ' > %q 2>&1\n' "$output"
  local result=0
  "$@" > "$output" 2>&1 || result=$?
  cat "$output"
  echo "COMMAND EXIT STATUS: $result"
  return "$result"
}

echo "========== COMPLETE-TARGET VERIFICATION RUN =========="
echo "RUN IDENTIFIER: $RUN_ID"
date -u "+RUN START UTC: %Y-%m-%dT%H:%M:%SZ"
echo "WORKING DIRECTORY: $PROJECT_DIR"
echo "REQUIRED RESULT: all three exact unconditional packing targets"
echo "STATUS.json is not read as verification evidence and will not be changed."

run lake env lean --version
run lake --version
run git --version
run python3 --version
# Fail before generating an audit if the main file/theorems are still missing.
run python3 scripts/audit_support.py requirements
run python3 scripts/audit_support.py generate --run-id "$RUN_ID"
run python3 scripts/audit_support.py preflight --run-id "$RUN_ID"
run python3 scripts/audit_support.py dependencies
run python3 scripts/audit_support.py snapshot --output "$BEFORE"

run lake build
# The actual main source is always explicitly checked, independently of Lake's default target.
run lake env lean ProofFormalization/MainTheorem.lean
capture "$PROOF_FILES" python3 scripts/audit_support.py files
while IFS= read -r source; do
  case "$source" in
    ProofFormalization/MainTheorem.lean|ProofFormalization/Audit.lean) continue ;;
  esac
  run lake env lean "$source"
done < "$PROOF_FILES"

capture "$AUDIT_OUTPUT" lake env lean ProofFormalization/Audit.lean
run python3 scripts/audit_support.py validate "$AUDIT_OUTPUT" --run-id "$RUN_ID"
run python3 scripts/audit_support.py preflight --run-id "$RUN_ID"
run python3 scripts/audit_support.py snapshot --output "$AFTER"
run python3 scripts/audit_support.py compare-snapshot "$BEFORE" "$AFTER"
run python3 scripts/audit_support.py dependencies

echo "COMPLETE-TARGET VERIFICATION: PASS"
echo "All project proof modules, the main source, exact unconditional target examples,"
echo "and every public theorem's current-run full-type/axiom audit passed."
echo "Allowed axioms: propext, Classical.choice, Quot.sound."
echo "Source/configuration/verification hashes are unchanged during this run."
echo "These are Lean compilation and axiom audits, not an independent external-kernel check."
