#!/usr/bin/env python3
"""Negative regression tests for the verification harness, not mathematical proofs."""
import contextlib
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

SPEC = importlib.util.spec_from_file_location("audit_support", Path(__file__).with_name("audit_support.py"))
AUDIT = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(AUDIT)
REAL_ROOT = AUDIT.ROOT
RUN = "test_current_run_001"


class AuditSupportTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="audit-support-test-")
        AUDIT.ROOT = Path(self.temporary.name)
        (AUDIT.ROOT / "ProofFormalization").mkdir()
        (AUDIT.ROOT / "scripts").mkdir()
        text = "namespace TailPacking\n" + "".join(
            f"theorem {name.split('.')[-1]} : True := by trivial\n" for name in AUDIT.MAIN_TARGETS) + "end TailPacking\n"
        (AUDIT.ROOT / AUDIT.MAIN_FILE).write_text(text)
        (AUDIT.ROOT / "ProofFormalization.lean").write_text("import ProofFormalization.MainTheorem\n")
        (AUDIT.ROOT / "lean-toolchain").write_text("leanprover/lean4:v4.28.0\n")
        (AUDIT.ROOT / "lakefile.toml").write_text('name = "parser_fixture"\n')
        (AUDIT.ROOT / "lake-manifest.json").write_text(json.dumps({"packages": [
            {"name": "mathlib", "type": "git", "rev": "8" * 40}]}))
        (AUDIT.ROOT / "verify.sh").write_text("#!/bin/sh\nexit 1\n")
        with contextlib.redirect_stdout(io.StringIO()):
            AUDIT.generate(RUN)

    def tearDown(self):
        AUDIT.ROOT = REAL_ROOT
        self.temporary.cleanup()

    def output(self, *, run=RUN, omit=None, bad_axiom=None, duplicate=None):
        lines = [f"AUDIT_RUN_BEGIN {run}"]
        for entry in AUDIT.inventory():
            name = entry["name"]
            if name == omit:
                continue
            lines += [f"AUDIT_TYPE_BEGIN {name}", f"{name} : Prop", f"AUDIT_TYPE_END {name}"]
            axes = "propext, Classical.choice, Quot.sound" if name != bad_axiom else "propext, sorryAx"
            lines += [f"'{name}' depends on axioms: [\n{axes}\n]"]
            if name == duplicate:
                lines += [f"'{name}' does not depend on any axioms"]
        return "\n".join(lines + [f"AUDIT_RUN_END {run}"])

    def validate(self, output):
        path = AUDIT.ROOT / "current-output.log"
        path.write_text(output)
        with contextlib.redirect_stdout(io.StringIO()):
            AUDIT.validate(path, RUN)

    def test_valid_current_output(self):
        self.validate(self.output())

    def test_rejects_stale_run(self):
        with self.assertRaisesRegex(ValueError, "stale|markers"):
            self.validate(self.output(run="old_completed_run"))

    def test_old_report_cannot_fill_missing_current_report(self):
        name = next(iter(AUDIT.MAIN_TARGETS))
        with self.assertRaisesRegex(ValueError, "coverage"):
            self.validate(self.output(run="old_completed_run") + "\n" + self.output(omit=name))

    def test_rejects_unexpected_axiom(self):
        with self.assertRaisesRegex(ValueError, "Unexpected axioms"):
            self.validate(self.output(bad_axiom=next(iter(AUDIT.MAIN_TARGETS))))

    def test_rejects_duplicate_report(self):
        with self.assertRaisesRegex(ValueError, "Duplicate axiom"):
            self.validate(self.output(duplicate=next(iter(AUDIT.MAIN_TARGETS))))

    def test_rejects_missing_actual_type(self):
        name = next(iter(AUDIT.MAIN_TARGETS))
        with self.assertRaisesRegex(ValueError, "complete-type output"):
            self.validate(self.output().replace(f"{name} : Prop", ""))

    def test_missing_main_fails(self):
        (AUDIT.ROOT / AUDIT.MAIN_FILE).unlink()
        with self.assertRaisesRegex(ValueError, "required source is missing"):
            AUDIT.require_main(AUDIT.inventory())

    def test_root_module_omission_fails(self):
        (AUDIT.ROOT / "ProofFormalization/Extra.lean").write_text("namespace Extra\ntheorem checked : True := by trivial\nend Extra\n")
        with self.assertRaisesRegex(ValueError, "omits module"):
            AUDIT.root_coverage()

    def test_comment_and_string_lexing(self):
        text = '/- a /- nested -/ comment -/\n#eval "not -- a /- comment -/"\ntheorem done\' : True := by trivial\n'
        clean = AUDIT.without_comments(text)
        self.assertIn('"not -- a /- comment -/"', clean)
        self.assertEqual(text.count("\n"), clean.count("\n"))
        self.assertNotIn("nested", clean)
        self.assertIn("done'", clean)

    def test_snapshot_rejects_changed_and_added_sources(self):
        before, after = AUDIT.ROOT / "before.json", AUDIT.ROOT / "after.json"
        with contextlib.redirect_stdout(io.StringIO()):
            AUDIT.snapshot(str(before))
            with (AUDIT.ROOT / AUDIT.MAIN_FILE).open("a") as target:
                target.write("\n-- Changed after compilation\n")
            AUDIT.snapshot(str(after))
        with self.assertRaisesRegex(ValueError, "changed during"):
            AUDIT.compare_snapshot(str(before), str(after))

    def test_audit_requires_exact_main_targets(self):
        generated = (AUDIT.ROOT / AUDIT.AUDIT_FILE).read_text()
        for name, target in AUDIT.MAIN_TARGETS.items():
            self.assertIn(f"example : {target} := {name}", generated)


class LeanAcceptanceTests(unittest.TestCase):
    def test_lean_rejects_remaining_mathematical_hypothesis(self):
        # This is intentionally rejected, temporary, and outside the delivered Lean sources.
        with tempfile.TemporaryDirectory(prefix="lean-target-negative-test-") as directory:
            path = Path(directory) / "RejectConditional.lean"
            path.write_text("import ProofFormalization.Target\n"
                            "namespace AuditInfrastructureTest\n"
                            "theorem conditional (h : TailPacking.OriginalTailPackingStatement) :\n"
                            "    TailPacking.OriginalTailPackingStatement := h\n"
                            "example : TailPacking.OriginalTailPackingStatement := conditional\n"
                            "end AuditInfrastructureTest\n")
            lake = Path.home() / ".elan/bin/lake"
            command = [str(lake), "env", "lean", str(path)]
            result = subprocess.run(command, cwd=REAL_ROOT, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print("NEGATIVE ACCEPTANCE COMMAND:", " ".join(command), flush=True)
            print(result.stdout, end="", flush=True)
            print("NEGATIVE ACCEPTANCE EXIT STATUS:", result.returncode, flush=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("Type mismatch", result.stdout)
            self.assertIn("OriginalTailPackingStatement →", result.stdout)


if __name__ == "__main__":
    unittest.main(verbosity=2)
