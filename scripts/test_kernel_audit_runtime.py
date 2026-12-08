#!/usr/bin/env python3
"""Run the actual auditor against tiny disposable Lean projects in CI.

The negative fixtures are never added to the mathematical library. They prove
that hidden axioms, sorryAx and inventory omissions cannot pass the gate.
"""
from pathlib import Path
import os
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CONFIG = '''name = "AuditFixture"
defaultTargets = ["Qatlib"]

[[lean_lib]]
name = "Qatlib"
requiresModuleSystem = true

[[lean_exe]]
name = "audit"
srcDir = "scripts"
supportInterpreter = true
'''
VALID = """module
public section
private theorem internal_ok : True := trivial
theorem visible_ok : True := internal_ok
"""


def run(root, *args, expected=0, marker=None):
    cmd = ["lake", *args]
    result = subprocess.run(cmd, cwd=root, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    print(result.stdout, end="")
    if (result.returncode == 0) != (expected == 0) or (marker and marker not in result.stdout):
        raise SystemExit(f"unexpected audit regression result: {cmd}, rc={result.returncode}, expected marker={marker}")


def main():
    runner_temp = os.environ.get("RUNNER_TEMP")
    if not runner_temp:
        raise SystemExit("runtime audit fixture requires an isolated CI RUNNER_TEMP")
    with tempfile.TemporaryDirectory(prefix="qatlib-audit-fixture-", dir=runner_temp) as scratch:
        root = Path(scratch)
        (root / "scripts").mkdir()
        (root / "Qatlib").mkdir()
        shutil.copyfile(ROOT / "scripts/audit.lean", root / "scripts/audit.lean")
        shutil.copyfile(ROOT / "lean-toolchain", root / "lean-toolchain")
        (root / "lakefile.toml").write_text(CONFIG)
        (root / "Qatlib.lean").write_text("module\npublic import Qatlib.Example\n")
        leaf = root / "Qatlib/Example.lean"
        leaf.write_text(VALID)
        run(root, "build", "Qatlib")
        run(root, "exe", "audit", marker="AXIOM_AUDIT_OK")
        run(root, "exe", "audit", "Qatlib.Example", marker="AXIOM_AUDIT_OK")
        leaf.write_text(VALID + "\nprivate axiom hidden_assumption : False\nprivate theorem hidden_proof : False := hidden_assumption\n")
        run(root, "build", "Qatlib")
        run(root, "exe", "audit", expected=1, marker="unexpected axiom")
        leaf.write_text(VALID + "\nprivate theorem hidden_sorry : False := by sorry\n")
        run(root, "build", "Qatlib")
        run(root, "exe", "audit", expected=1, marker="sorryAx")
        leaf.write_text(VALID)
        run(root, "build", "Qatlib")
        (root / "Qatlib/Omitted.lean").write_text(VALID)
        run(root, "exe", "audit", expected=1, marker="inventory mismatch")
    print("KERNEL_AUDIT_RUNTIME_REGRESSIONS_OK")


if __name__ == "__main__":
    main()
