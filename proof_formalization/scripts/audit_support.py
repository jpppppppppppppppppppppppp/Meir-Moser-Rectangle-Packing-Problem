#!/usr/bin/env python3
"""Coverage and log validation around Lean's own proof checking.

This program is not an independent kernel. It verifies source coverage, pinned
inputs, exact-target acceptance commands, and the current run's axiom reports.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import shlex
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = frozenset({"propext", "Classical.choice", "Quot.sound"})
MAIN_FILE = "ProofFormalization/MainTheorem.lean"
MAIN_TARGETS = {
    "TailPacking.original_tail_packing": "TailPacking.OriginalTailPackingStatement",
    "TailPacking.geometric_tail_packing": "TailPacking.GeometricTailPackingStatement",
    "TailPacking.finite_tail_packing": "TailPacking.FiniteTailPackingStatement",
}
AUDIT_FILE = "ProofFormalization/Audit.lean"
INVENTORY_FILE = "audit_theorems.json"
RUN_PATTERN = re.compile(r"[A-Za-z0-9_-]{8,96}\Z")
FORBIDDEN = re.compile(r"\b(sorry|admit|sorryAx|axiom|unsafe|native_decide|implemented_by|extern)\b")


def without_comments(text: str, *, mask_strings: bool = False) -> str:
    """Lex nested comments and quoted strings, preserving character positions.

    Apostrophes are part of ordinary Lean identifiers, not string delimiters.
    Comments embedded in a string are not parsed as comments. The integrity scan
    also masks strings, avoiding false positives from explanatory output text.
    """
    result: list[str] = []
    pos = depth = 0
    quoted = escaped = False
    while pos < len(text):
        pair, char = text[pos:pos + 2], text[pos]
        if depth:
            if pair == "/-":
                depth += 1
                result.append("  ")
                pos += 2
            elif pair == "-/":
                depth -= 1
                result.append("  ")
                pos += 2
            else:
                result.append("\n" if char == "\n" else " ")
                pos += 1
        elif quoted:
            result.append(char if not mask_strings or char == "\n" else " ")
            pos += 1
            if escaped:
                escaped = False
            elif char == "\\":
                escaped = True
            elif char == '"':
                quoted = False
        elif pair == "/-":
            depth = 1
            result.append("  ")
            pos += 2
        elif pair == "--":
            end = text.find("\n", pos)
            if end < 0:
                end = len(text)
            result.append(" " * (end - pos))
            pos = end
        else:
            quoted = char == '"'
            result.append(" " if quoted and mask_strings else char)
            pos += 1
    if depth or quoted:
        raise ValueError("Unclosed Lean block comment or quoted string")
    return "".join(result)


def project_modules() -> list[Path]:
    """Implementation modules; the generated audit is compiled separately."""
    return sorted(p for p in (ROOT / "ProofFormalization").rglob("*.lean")
                  if p.relative_to(ROOT).as_posix() != AUDIT_FILE)


def lean_files() -> list[Path]:
    """Exactly the root and proof modules claimed by the final routine check.

    checks/*.lean are retained development audits, not the current final audit.
    Their old logs are never inputs to validate().
    """
    return [ROOT / "ProofFormalization.lean", *project_modules(), ROOT / AUDIT_FILE]


def inventory() -> list[dict]:
    entries = []
    seen = set()
    pattern = re.compile(r"(?:@\[[^\]]+\]\s*)*"
                         r"(?P<mods>(?:(?:private|protected|noncomputable|public)\s+)*)"
                         r"(?:theorem|lemma)\s+(?P<name>[A-Za-z_][A-Za-z0-9_'.]*)")
    for path in project_modules():
        scopes: list[str] = []
        clean = without_comments(path.read_text(), mask_strings=True)
        for line_number, original in enumerate(clean.splitlines(), 1):
            line = original.strip()
            namespace = re.fullmatch(r"namespace\s+(\S+)", line)
            if namespace:
                scopes.append(namespace.group(1))
                continue
            if re.fullmatch(r"(?:noncomputable\s+)?section(?:\s+\S+)?", line):
                scopes.append("")
                continue
            if re.fullmatch(r"end(?:\s+\S+)?", line):
                if not scopes:
                    raise ValueError(f"Unmatched end: {path}:{line_number}")
                scopes.pop()
                continue
            declaration = pattern.match(line)
            if not declaration:
                if re.match(r"(?:@\[[^\]]+\]\s*)*(?:theorem|lemma)\b", line):
                    raise ValueError(f"Unrecognized theorem declaration: {path}:{line_number}")
                continue
            if "private" in declaration.group("mods").split():
                continue
            short = declaration.group("name")
            if short.startswith("_root_."):
                name = short[len("_root_."):]
            else:
                name = ".".join([scope for scope in scopes if scope] + [short])
            if name in seen:
                raise ValueError(f"Duplicate public theorem name: {name}")
            seen.add(name)
            entries.append({"name": name, "file": path.relative_to(ROOT).as_posix(), "line": line_number})
        if scopes:
            raise ValueError(f"Unclosed namespace/section in {path}")
    return entries


def require_main(entries: list[dict]) -> None:
    if not (ROOT / MAIN_FILE).is_file():
        raise ValueError(f"COMPLETE-TARGET CHECK FAILED: required source is missing: {MAIN_FILE}")
    names = {entry["name"]: entry for entry in entries}
    for name in MAIN_TARGETS:
        if name not in names or names[name]["file"] != MAIN_FILE:
            raise ValueError(f"COMPLETE-TARGET CHECK FAILED: {MAIN_FILE} must declare theorem {name}")


def checked_run_id(run_id: str) -> str:
    if not RUN_PATTERN.fullmatch(run_id):
        raise ValueError("Invalid run identifier")
    return run_id


def audit_text(entries: list[dict], run_id: str) -> str:
    checked_run_id(run_id)
    lines = ["import ProofFormalization", "", "/-!",
             "Generated final audit. Lean checks the proofs; Python validates coverage and this run's reports.",
             "Exact target examples reject main declarations with remaining mathematical premises.",
             "-/", "", f'#eval IO.println "AUDIT_RUN_BEGIN {run_id}"', ""]
    for name, target in MAIN_TARGETS.items():
        lines += [f"-- Required unconditional target: {name}",
                  f"example : {target} := {name}", ""]
    for target in MAIN_TARGETS.values():
        lines += ["set_option pp.all true in", f"#print {target}", ""]
    for entry in entries:
        name = entry["name"]
        lines += [f"-- {entry['file']}:{entry['line']}",
                  f'#eval IO.println "AUDIT_TYPE_BEGIN {name}"',
                  "set_option pp.all true in", f"#check @{name}",
                  f'#eval IO.println "AUDIT_TYPE_END {name}"',
                  f"#print axioms {name}", ""]
    lines += [f'#eval IO.println "AUDIT_RUN_END {run_id}"', ""]
    return "\n".join(lines)


def generate(run_id: str = "prepared_audit") -> None:
    """Prepare generated files; this command alone never claims verification."""
    entries = inventory()
    (ROOT / INVENTORY_FILE).write_text(json.dumps(entries, indent=2) + "\n")
    (ROOT / AUDIT_FILE).write_text(audit_text(entries, run_id))
    print(f"Prepared audit for {len(entries)} public theorems; no verification claim is made.")


def root_coverage() -> None:
    root_file = ROOT / "ProofFormalization.lean"
    if not root_file.is_file():
        raise ValueError("Missing root library source: ProofFormalization.lean")
    clean = without_comments(root_file.read_text(), mask_strings=True)
    imports = set()
    for line in clean.splitlines():
        match = re.fullmatch(r"\s*import\s+(.+?)\s*", line)
        if match:
            imports.update(match.group(1).split())
    for path in project_modules():
        module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        if module not in imports:
            raise ValueError(f"Root library build omits module: {module}")
    if "ProofFormalization.Audit" in imports:
        raise ValueError("Root must not import Audit.lean: that would create an import cycle")


def preflight(run_id: str | None = None) -> None:
    entries = inventory()
    require_main(entries)
    root_coverage()
    if json.loads((ROOT / INVENTORY_FILE).read_text()) != entries:
        raise ValueError("Stale theorem inventory; generate the current audit first")
    actual_audit = (ROOT / AUDIT_FILE).read_text()
    if run_id is None:
        match = re.search(r'AUDIT_RUN_BEGIN ([A-Za-z0-9_-]+)', actual_audit)
        if not match:
            raise ValueError("The generated audit has no run identifier")
        run_id = match.group(1)
    if actual_audit != audit_text(entries, run_id):
        raise ValueError("Audit source differs from the complete generated type/axiom/exact-target audit")
    for path in lean_files():
        clean = without_comments(path.read_text(), mask_strings=True)
        match = FORBIDDEN.search(clean)
        if match:
            line = clean.count("\n", 0, match.start()) + 1
            raise ValueError(f"Forbidden source token {match.group()}: {path.relative_to(ROOT)}:{line}")
    for filename in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        if not (ROOT / filename).is_file():
            raise ValueError(f"Missing pinned configuration: {filename}")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    packages = manifest.get("packages", [])
    if not any(package.get("name") == "mathlib" for package in packages):
        raise ValueError("Mathlib is missing from the resolved manifest")
    for package in packages:
        if package.get("type") == "git" and not re.fullmatch(r"[0-9a-f]{40}", package.get("rev", "")):
            raise ValueError(f"Dependency is not pinned to a full Git revision: {package.get('name')}")
    print(f"PREFLIGHT PASS: {len(project_modules())} root-covered proof modules, "
          f"{len(entries)} public theorem audits; all three unconditional targets required.")
    print("Private helpers are compiled and source-scanned; their used dependencies are audited transitively.")


def validate(path: str | Path, run_id: str | None = None) -> None:
    output = Path(path).read_text()
    entries = json.loads((ROOT / INVENTORY_FILE).read_text())
    require_main(entries)
    if run_id is None:
        raise ValueError("validate requires this run's explicit --run-id; historical logs are not accepted")
    checked_run_id(run_id)
    if re.search(r"\berror(?:\([^\n)]*\))?:|declaration uses 'sorry'", output):
        raise ValueError("Lean reported an error or unfinished declaration in the current audit")
    lines = output.splitlines()
    begin, end = f"AUDIT_RUN_BEGIN {run_id}", f"AUDIT_RUN_END {run_id}"
    if lines.count(begin) != 1 or lines.count(end) != 1 or lines.index(begin) >= lines.index(end):
        raise ValueError("Missing, duplicated, out-of-order, or stale current-run audit markers")
    payload = "\n".join(lines[lines.index(begin) + 1:lines.index(end)])
    reports: dict[str, set[str]] = {}
    expression = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
    for match in expression.finditer(payload):
        name, raw = match.groups()
        if name in reports:
            raise ValueError(f"Duplicate axiom report: {name}")
        reports[name] = {item.strip() for item in (raw or "").split(",") if item.strip()}
    expected = [entry["name"] for entry in entries]
    if set(reports) != set(expected):
        raise ValueError(f"Axiom report coverage mismatch; missing={sorted(set(expected) - set(reports))}, "
                         f"unexpected={sorted(set(reports) - set(expected))}")
    for name in expected:
        start_marker, end_marker = f"AUDIT_TYPE_BEGIN {name}", f"AUDIT_TYPE_END {name}"
        payload_lines = payload.splitlines()
        if payload_lines.count(start_marker) != 1 or payload_lines.count(end_marker) != 1:
            raise ValueError(f"Missing or duplicate complete-type markers for {name}")
        start, finish = payload_lines.index(start_marker), payload_lines.index(end_marker)
        type_output = "\n".join(payload_lines[start + 1:finish])
        if finish <= start or name not in type_output or ":" not in type_output:
            raise ValueError(f"Missing actual complete-type output for {name}")
        unexpected = reports[name] - ALLOWED
        if unexpected:
            raise ValueError(f"Unexpected axioms for {name}: {sorted(unexpected)}")
    union = set().union(*reports.values())
    print(f"CURRENT-RUN AXIOM AUDIT PASS: {len(expected)} unique theorem reports and complete-type blocks.")
    print("Reported axiom union: " + (", ".join(sorted(union)) or "empty"))
    print("The generated Lean audit also checked each of the three exact unconditional target types.")


def source_hashes() -> dict[str, str]:
    paths = set(lean_files())
    paths.update(ROOT / name for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
                                         INVENTORY_FILE, "verify.sh"))
    paths.update((ROOT / "scripts").rglob("*.py"))
    return {path.relative_to(ROOT).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in sorted(paths)}


def snapshot(output: str | None = None) -> None:
    hashes = source_hashes()
    if output:
        Path(output).write_text(json.dumps(hashes, indent=2) + "\n")
        print(f"Recorded {len(hashes)} proof/configuration/verification-source SHA-256 hashes: {output}")
    else:
        for name, digest in hashes.items():
            print(digest, name)


def compare_snapshot(before: str, after: str) -> None:
    old, new = json.loads(Path(before).read_text()), json.loads(Path(after).read_text())
    changed = sorted(name for name in old.keys() | new.keys() if old.get(name) != new.get(name))
    if changed:
        raise ValueError("Source inventory or content changed during verification: " + ", ".join(changed))
    print(f"SOURCE HASH CHECK PASS: all {len(old)} files unchanged before/after this run.")


def logged_command(command: list[str]) -> str:
    print("COMMAND: " + shlex.join(command), flush=True)
    result = subprocess.run(command, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="" if result.stdout.endswith("\n") else "\n", flush=True)
    print(f"COMMAND EXIT STATUS: {result.returncode}", flush=True)
    if result.returncode:
        raise ValueError("Dependency inspection failed: " + shlex.join(command))
    return result.stdout.strip()


def dependencies() -> None:
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    packages_dir = ROOT / manifest.get("packagesDir", ".lake/packages")
    for package in manifest["packages"]:
        if package.get("type") != "git":
            raise ValueError(f"Unsupported unpinned dependency type: {package.get('name')}")
        directory = packages_dir / package["name"]
        revision = logged_command(["git", "-C", str(directory), "rev-parse", "HEAD"])
        if revision != package["rev"]:
            raise ValueError(f"Installed dependency revision differs from manifest: {package['name']}")
        changes = logged_command(["git", "-C", str(directory), "status", "--porcelain", "--untracked-files=no"])
        if changes:
            raise ValueError(f"Tracked dependency sources have local modifications: {package['name']}")
    print("PINNED DEPENDENCY CHECK PASS: resolved revisions match installed clean Git checkouts.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="mode", required=True)
    for mode in ("generate", "preflight", "validate"):
        command = commands.add_parser(mode)
        if mode == "validate":
            command.add_argument("output")
        command.add_argument("--run-id")
    command = commands.add_parser("snapshot")
    command.add_argument("--output")
    command = commands.add_parser("compare-snapshot")
    command.add_argument("before")
    command.add_argument("after")
    for mode in ("files", "requirements", "dependencies"):
        commands.add_parser(mode)
    args = parser.parse_args()
    if args.mode == "generate":
        generate(args.run_id or "prepared_audit")
    elif args.mode == "preflight":
        preflight(args.run_id)
    elif args.mode == "validate":
        validate(args.output, args.run_id)
    elif args.mode == "snapshot":
        snapshot(args.output)
    elif args.mode == "compare-snapshot":
        compare_snapshot(args.before, args.after)
    elif args.mode == "files":
        for path in lean_files():
            print(path.relative_to(ROOT).as_posix())
    elif args.mode == "requirements":
        entries = inventory()
        require_main(entries)
        root_coverage()
        print("Required main theorem declarations and root coverage are present; Lean acceptance is still required.")
    elif args.mode == "dependencies":
        dependencies()


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, json.JSONDecodeError) as error:
        print(f"AUDIT FAILURE: {error}", file=sys.stderr)
        sys.exit(1)
