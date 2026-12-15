"""Offline command contracts. Run after building get_cache on a POSIX host."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

EXE = Path(__file__).resolve().parents[1] / ".lake/build/bin/get_cache"

DRIVER = r'''#!/usr/bin/env python3
import json, os, pathlib, sys
name = pathlib.Path(sys.argv[0]).name
args = sys.argv[1:]
with open(os.getenv("CALLS","commands.jsonl"), "a") as log:
    print(json.dumps([name, args, os.getenv("LAKE_ARTIFACT_CACHE")]), file=log)
if name == "cache":
    root = pathlib.Path(os.environ["CALLS"]).parent
    assert pathlib.Path.cwd() == root / ".lake/packages/mathlib"
    assert args == ["get", "Archive.Sensitivity"]
    if os.getenv("MATHLIB_CACHE_DIR"):
        assert pathlib.Path(os.environ["MATHLIB_CACHE_DIR"]) == root / "relative-cache"
    if os.getenv("ARCHIVE_FAILED"):
        sys.exit(7)
if name == "git":
    print("a" * 40)
if name == "curl":
    if os.getenv("MISS"):
        sys.exit(22)
    pathlib.Path(args[args.index("--output")+1]).write_text('"2026-03-17"\n["1","a.ltar"]\n')
if name == "lake" and args[:2] == ["--no-build", "build"] and os.getenv("STALE"):
    sys.exit(3)
if name == "lake" and args[:3] == ["exe", "mathlib/cache", "get"] and os.getenv("UPSTREAM_FAILED"):
    sys.exit(1)
'''


@unittest.skipUnless(os.name == "posix", "uses POSIX command stubs")
class TestGetCache(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        for name in ("lake", "curl", "git"):
            tool = self.root / name
            tool.write_text(DRIVER)
            tool.chmod(0o755)
        (self.root / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
        dep = self.root / ".lake/packages/Qatlib"
        (dep / "Qatlib").mkdir(parents=True)
        (dep / "lake-cache.toml").write_text('revisionEndpoint = "https://example.invalid"\n')
        (dep / "Qatlib/Base.lean").write_text("module\npublic import Mathlib.Data.Real.Basic\n")
        (dep / "Qatlib/Leaf.lean").write_text(
            "module\n/- import Qatlib.Missing -/\npublic import Qatlib.Base\nimport QuantumInfo.State\n")
        archive = self.root / ".lake/packages/mathlib/Archive"
        archive.mkdir(parents=True)
        native = archive.parent / ".lake/build/bin/cache"
        native.parent.mkdir(parents=True)
        native.write_text(DRIVER)
        native.chmod(0o755)
        (archive / "Sensitivity.lean").write_text("module\npublic import Mathlib.Data.Nat.Basic\n")
        phys = self.root / ".lake/packages/Physlib/QuantumInfo"
        phys.mkdir(parents=True)
        (phys / "State.lean").write_text("module\nimport Mathlib.Data.Nat.Basic\n")

    def invoke(self, *args, expected=0, **flags):
        log = self.root / "commands.jsonl"
        log.write_text("")
        result = subprocess.run([EXE, *args], cwd=self.root, capture_output=True, text=True,
                                env={"CALLS":str(log), "TMPDIR": str(self.root), "PATH": str(self.root) + os.pathsep + os.environ["PATH"], **flags})
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        self.stdout = result.stdout
        return [json.loads(line) for line in log.read_text().splitlines()]

    def test_plan_deduplicates_transitive_imports_without_network(self):
        self.assertEqual(self.invoke("--plan", "Qatlib.Leaf", "Qatlib.Base"), [])
        self.assertIn("Qatlib modules: 2, Physlib modules: 1, Mathlib cache roots: 2", self.stdout)

    def test_lazy_cache_checks_exact_targets_and_propagates_miss(self):
        calls = self.invoke("--only", "Qatlib.Leaf", "Qatlib.Base")
        lake = [args for cmd, args, _ in calls if cmd == "lake"]
        self.assertEqual(lake[0], ["exe", "mathlib/cache", "get", "Mathlib.Data.Nat.Basic", "Mathlib.Data.Real.Basic"])
        self.assertIn("--mappings-only", lake[1])
        self.assertEqual(lake[2], ["--no-build", "build", "+QuantumInfo.State"])
        self.assertEqual(lake[3][:2], ["cache", "add"])
        self.assertIn("--service=qatlib-r2", lake[3])
        self.assertEqual(lake[4], ["--no-build", "build", "+Qatlib.Leaf", "+Qatlib.Base"])
        self.invoke("--only", "Qatlib.Base", STALE="yes", expected=3)
        miss = self.invoke("--only", "Qatlib.Base", MISS="yes", expected=1)
        self.assertEqual(sum(cmd == "curl" for cmd, *_ in miss), 2)
        self.assertFalse(any("build" in args for _, args, _ in miss))

    def test_source_verifies_upstream_and_disables_artifact_cache(self):
        calls = self.invoke("--source", "Qatlib.Base")
        self.assertEqual(calls[-2][1], ["--no-build", "build", "+Mathlib.Data.Real.Basic"])
        self.assertEqual(calls[-1], ["lake", ["--no-cache", "build", "+Qatlib.Base"], "false"])
        for flag in ("STALE", "UPSTREAM_FAILED"):
            calls = self.invoke("--source", "Qatlib.Base", expected=1, **{flag: "1"})
            self.assertFalse(any("--no-cache" in args for _, args, _ in calls))

    def test_prepared_upstream_is_checked_only_once(self):
        (self.root / ".lake/packages/mathlib/.lake/build/lib/lean").mkdir(parents=True)
        calls = self.invoke("--source", "Qatlib.Base")
        self.assertEqual([args for _, args, _ in calls], [
            ["--no-build", "build", "+Mathlib.Data.Real.Basic"],
            ["--no-cache", "build", "+Qatlib.Base"]])

    def test_repo_and_source_build_request_the_extra_archive_root(self):
        dep = self.root / ".lake/packages/Qatlib"
        (dep / "Qatlib.lean").write_text("module\npublic import Qatlib.Base\npublic import Archive.Sensitivity\n")
        roots = ["exe", "mathlib/cache", "get", "Mathlib"]
        calls = self.invoke("--no-physlib", "--no-qatlib", MATHLIB_CACHE_DIR="relative-cache")
        self.assertEqual(calls[0][1], roots)
        self.assertEqual(calls[1][:2], ["cache", ["get", "Archive.Sensitivity"]])
        self.assertEqual(self.invoke("--after-mathlib", ARCHIVE_FAILED="yes", expected=1)[0][1], calls[1][1])
        calls = self.invoke("--source", "Qatlib")
        self.assertEqual(calls[0][1], roots)
        self.assertEqual(calls[1][:2], ["cache", ["get", "Archive.Sensitivity"]])
        self.assertEqual(calls[2][1], ["--no-build", "build", "+Archive.Sensitivity",
                                      "+Mathlib.Data.Nat.Basic", "+Mathlib.Data.Real.Basic"])
        self.assertEqual(calls[-1], ["lake", ["--no-cache", "build", "Qatlib"], "false"])
        stale = self.invoke("--source", "Qatlib", STALE="yes", expected=1)
        self.assertFalse(any("--no-cache" in args for _, args, _ in stale))

    def test_long_selections_retain_the_archive_root(self):
        lines = ["import Mathlib.VeryLongExample.Module" + str(i) for i in range(800)]
        (self.root / ".lake/packages/Qatlib/Qatlib/Many.lean").write_text(
            "module\nimport Archive.Sensitivity\n" + "\n".join(lines) + "\n")
        calls = self.invoke("--source", "Qatlib.Many")
        self.assertEqual(calls[0][1], ["exe", "mathlib/cache", "get", "Mathlib"])
        self.assertEqual(calls[1][:2], ["cache", ["get", "Archive.Sensitivity"]])
        self.assertIn("+Archive.Sensitivity", calls[2][1])

    def test_exact_archive_import_prepares_external_prerequisites_first(self):
        leaf=self.root / ".lake/packages/Qatlib/Qatlib/ArchiveUser.lean"
        leaf.write_text("module\nimport Archive.Sensitivity\n")
        calls=self.invoke("--source", "Qatlib.ArchiveUser")
        self.assertEqual(calls[0][1], ["exe", "mathlib/cache", "get", "Mathlib.Data.Nat.Basic"])
        self.assertEqual(calls[1][:2], ["cache", ["get", "Archive.Sensitivity"]])
        for mode in ("--source", "--only"):
            failed=self.invoke(mode,"Qatlib.ArchiveUser",ARCHIVE_FAILED="yes",expected=1)
            self.assertEqual(len(failed),2)

    def test_invalid_selections_do_not_fall_back_to_the_full_library(self):
        for args in [("--only",), ("--only", "Qatlib"), ("--only", "Qatlib..."),
                     ("--source", "../Leaf"), ("--only", "--no-physlib"), ("--typo",)]:
            self.assertEqual(self.invoke(*args, expected=2), [])
        self.assertEqual(self.invoke("--no-mathlib", "--no-physlib", "--no-qatlib"), [])


if __name__ == "__main__":
    unittest.main()
