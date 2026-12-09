#!/usr/bin/env python3
"""Offline contracts for the single-library Lean kernel axiom auditor."""

from __future__ import annotations

from pathlib import Path
import re
import tomllib
import unittest

ROOT = Path(__file__).resolve().parents[1]


def lakefile_violations(text: str) -> list[str]:
    data = tomllib.loads(text)
    violations: list[str] = []
    library_names = [library["name"] for library in data.get("lean_lib", [])]
    executable_names = [executable["name"] for executable in data.get("lean_exe", [])]
    if data.get("testDriver") is not None:
        violations.append("testDriver is configured")
    if library_names != ["Qatlib"]:
        violations.append(f"lean_lib targets are {library_names!r}")
    if "audit" not in executable_names:
        violations.append("lake exe audit is not registered")
    if "test" in executable_names:
        violations.append("legacy lake exe test is registered")
    return violations


class SingleLibraryAxiomAuditContracts(unittest.TestCase):
    def test_lake_registers_only_qatlib_and_audit(self):
        lakefile = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
        self.assertEqual(lakefile_violations(lakefile), [])

    def test_lakefile_rejects_legacy_strict_consumer_gate(self):
        legacy = """
testDriver = "test"

[[lean_lib]]
name = "Qatlib"

[[lean_lib]]
name = "QatlibTests"
srcDir = "verification"

[[lean_exe]]
name = "audit"

[[lean_exe]]
name = "test"
"""
        violations = lakefile_violations(legacy)
        self.assertIn("testDriver is configured", violations)
        self.assertIn("lean_lib targets are ['Qatlib', 'QatlibTests']", violations)
        self.assertIn("legacy lake exe test is registered", violations)

    def test_audit_enumerates_and_checks_the_real_qatlib_inventory(self):
        audit = (ROOT / "scripts/audit.lean").read_text(encoding="utf-8")
        required = (
            "libraryAuditModules",
            "rootAuditModules",
            "assertLibraryInventory",
            "AXIOM_AUDIT_ERROR: Qatlib.lean inventory mismatch",
            "AXIOM_AUDIT_ERROR: no Qatlib Lean sources found",
            "AXIOM_AUDIT_ERROR: missing Qatlib module",
            "import all",
            "env.header.moduleNames",
            "data.constNames",
            "isPrivateName",
            "collectAxioms",
        )
        for marker in required:
            self.assertIn(marker, audit)
        self.assertNotIn("verification", audit)
        self.assertNotIn("QatlibTests", audit)
        self.assertNotIn("build QatlibTests", audit)

    def test_audit_rejects_any_axiom_outside_the_standard_whitelist(self):
        audit = (ROOT / "scripts/audit.lean").read_text(encoding="utf-8")
        whitelist = "let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]"
        rejection = "AXIOM_AUDIT_ERROR: unexpected axiom"
        self.assertIn(whitelist, audit)
        self.assertIn(rejection, audit)
        self.assertNotIn("`sorryAx`", whitelist)
        self.assertNotIn("`Lean.ofReduceBool`", whitelist)
        self.assertNotIn("`native_decide`", whitelist)
        self.assertIn("no Qatlib declarations audited", audit)
        self.assertIn("no public Qatlib declarations audited", audit)
        self.assertIn("no private Qatlib declarations audited", audit)

    def test_current_qatlib_root_imports_match_the_source_inventory(self):
        source_modules = {
            ".".join(path.relative_to(ROOT).with_suffix("").parts)
            for path in (ROOT / "Qatlib").rglob("*.lean")
        }
        root_source = (ROOT / "Qatlib.lean").read_text(encoding="utf-8")
        root_imports = {
            match.group(1)
            for match in re.finditer(
                r"^\s*public\s+import\s+(Qatlib(?:\.[A-Za-z0-9_]+)*)\s*$",
                root_source,
                flags=re.MULTILINE,
            )
        }
        expected = source_modules
        self.assertTrue(source_modules)
        self.assertEqual(root_imports, expected)

    def test_release_audit_and_periodic_public_replay_are_separate(self):
        build = (ROOT / ".github/workflows/build.yml").read_text(encoding="utf-8")
        replay = (ROOT / ".github/workflows/kernel-replay.yml").read_text(encoding="utf-8")
        audit_step = build.split("      - name: Run kernel soundness and transitive axiom audit", 1)[1].split("      - name:", 1)[0]
        self.assertIn("lake exe audit", audit_step)
        self.assertIn("set -o pipefail", audit_step)
        self.assertNotIn("continue-on-error", audit_step)
        # Only a successfully verified exact signed Staging receipt may
        # replace the local audit; ordinary/native cache hits never do.
        self.assertEqual(
            [line.strip() for line in audit_step.splitlines() if line.strip().startswith("if:")],
            ["if: steps.receipt.outputs.reuse != 'true'"],
        )
        preflight = build.split("      - name: Try an independently trusted exact Staging receipt",1)[1].split("      - name:",1)[0]
        self.assertIn("github.repository == 'quantum-atlas-ai/qatlib'", preflight)
        self.assertIn("steps.check_r2.outputs.hit_kind == 'exact'", preflight)
        self.assertIn("scripts/public_receipt.py", preflight)
        self.assertIn("echo 'reuse=true'", preflight)
        self.assertNotIn("|| true", audit_step)
        self.assertNotIn("lake exe test", build + replay)
        self.assertNotIn("QatlibTests", build + replay)
        self.assertNotIn("kernel-replay", build)
        self.assertNotIn("leanchecker --fresh", build)
        self.assertIn("github.repository == 'quantum-atlas-ai/qatlib'", replay)
        self.assertIn("runs-on: ubuntu-latest", replay)
        self.assertNotIn("QATLIB_BUILD_RUNNERS", replay)
        self.assertNotIn("self-hosted", "\n".join(line for line in replay.splitlines() if not line.lstrip().startswith("#")))
        self.assertNotIn("pull_request:", replay)
        self.assertNotIn("push:", replay)
        self.assertIn("cron: '17 3 * * 0'", replay)
        self.assertIn("lake --fail-fast --no-build build Qatlib", replay)
        self.assertIn('cmp "$RUNNER_TEMP/revision.jsonl" "$RUNNER_TEMP/inputs.jsonl"', replay)
        self.assertIn("LAKE_ARTIFACT_CACHE=false lake --fail-fast build --wfail", replay)
        self.assertIn('lake env leanchecker --fresh "${REPLAY_MODULE:-Qatlib}"', replay)

    def test_protected_check_names_and_cache_contracts_are_preserved(self):
        build = (ROOT / ".github/workflows/build.yml").read_text(encoding="utf-8")
        for marker in (
            "name: Build",
            "name: Compile and audit Lean inputs",
            "name: Build and kernel audit",
            "lake exe get_cache --no-qatlib",
            'LAKE_ARTIFACT_CACHE: "true"',
            "lake cache get",
        ):
            self.assertIn(marker, build)

    def test_historical_verification_is_not_a_build_trigger_or_library_target(self):
        build = (ROOT / ".github/workflows/build.yml").read_text(encoding="utf-8")
        self.assertNotIn("- 'verification/**'", build)
        self.assertNotIn("'verification/**'", build)


if __name__ == "__main__":
    unittest.main()
