"""Regression contracts for the actual Lean Build and R2 compiled-artifact gates.
No DocGen, dependency graph or documentation snapshots are imported or run.
"""
from __future__ import annotations
import ast
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import textwrap
import unittest
from unittest.mock import patch

SOURCE = Path(__file__).resolve().parents[1]

class BuildContracts(unittest.TestCase):
    def test_build_retries_partial_cache_transfers_in_the_same_directory(self):
        workflow = (SOURCE / ".github/workflows/build.yml").read_text()
        step = workflow.split("      - name: Fetch Mathlib, Physlib, and Qatlib caches\n", 1)[1]
        command = textwrap.dedent(step.split("        run: |\n", 1)[1].split("\n      - name:", 1)[0])
        command = (command.replace("${{ steps.check_r2.outputs.found }}", "true")
                   .replace("${{ github.workspace }}", "$PWD")
                   .replace("${{ steps.check_r2.outputs.mapping }}", "mapping"))
        lake = """#!/bin/sh
echo "$1" >> "$RUNNER_TEMP/calls"
if [ "$1" = exe ]; then exit "$UPSTREAM_EXIT"; fi
if [ ! -f "$LAKE_CACHE_DIR/first-object" ]; then
  touch "$LAKE_CACHE_DIR/first-object"
  exit 55
fi
exit "$RETRY_EXIT"
"""
        for upstream, retry, result, calls in ((0, 0, 0, ["exe", "cache", "cache"]),
                                                (0, 55, 55, ["exe", "cache", "cache", "cache"]),
                                                (1, 0, 1, ["exe"])):
            with self.subTest(upstream=upstream, retry=retry), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                for name, script in (("lake", lake), ("sleep", "#!/bin/sh\nexit 0\n")):
                    (root / name).write_text(script)
                    (root / name).chmod(0o755)
                env = {**os.environ, "PATH": directory + os.pathsep + os.environ["PATH"],
                       "LAKE_CACHE_DIR": str(root / "cache"), "RUNNER_TEMP": directory,
                       "CACHE_REPO": "quantum-atlas-ai/qatlib", "UPSTREAM_EXIT": str(upstream),
                       "RETRY_EXIT": str(retry)}
                run = subprocess.run(["bash", "-c", command], cwd=root, env=env, capture_output=True)
                self.assertEqual(run.returncode, result, run.stderr)
                self.assertEqual((root / "calls").read_text().splitlines(), calls)

    def test_selector_covers_all_build_triggers(self):
        build = (SOURCE / ".github/workflows/build.yml").read_text()
        paths = build.split("paths: &build-paths\n", 1)[1].split("  pull_request:", 1)[0]
        expected = [line.split("'", 2)[1] for line in paths.splitlines() if "- '" in line]
        build_selector = build.split("          patterns = ", 1)[1].split("          build = True", 1)[0]
        self.assertEqual(set(ast.literal_eval(build_selector.strip())), set(expected))

    def test_build_selection_and_required_result_for_documentation_and_lean_changes(self):
        workflow = (SOURCE / ".github/workflows/build.yml").read_text()
        self.assertNotIn("paths:", workflow.split("  pull_request:", 1)[1].split("  workflow_dispatch:", 1)[0])
        selector = workflow.split("          python3 - <<'PY'\n", 1)[1].split("          PY\n", 1)[0]
        gate = workflow.split("      - name: Report required build result\n", 1)[1].split("        run: |\n", 1)[1]
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "output"
            for changes, required in (
                    (b"M\0README.md\0M\0CHANGELOG.md\0A\0docs/design.md\0", False),
                    (b"M\0README.md\0D\0Qatlib/Example.lean\0", True),
                    (b"M\0verification/QatlibTests/PublicModuleInterface.lean\0", True),
                    (b"A\0verification/QatlibTests/NewConsumer.lean\0", True),
                    (b"M\0verification/QatlibTests.lean\0", True),
                    (b"M\0docbuild/lakefile.toml\0", False),
                    (b"M\0scripts/docs_cache.py\0", False),
                    (b"R100\0Qatlib/Example.lean\0docs/Example.lean\0", True),
                    (b"R095\0docs/Example.lean\0Qatlib/Example.lean\0", True),
                    (b"R100\0README.md\0docs/new\nname.md\0", False),
                    (b"C100\0docs/Example.lean\0verification/Example.lean\0", True),
            ):
                with self.subTest(changes=changes), patch.dict(os.environ, {
                        "EVENT_NAME": "pull_request", "BASE_SHA": "base", "GITHUB_OUTPUT": str(output)}), \
                        patch.object(subprocess, "check_output", return_value=changes) as diff:
                    output.write_text("")
                    exec(compile(textwrap.dedent(selector), "build-selector", "exec"), {})
                    self.assertEqual(output.read_text(), f"build={str(required).lower()}\n")
                    self.assertEqual(diff.call_args.args[0][-1], "base...HEAD")
                    self.assertIn("--name-status", diff.call_args.args[0])
            for selected, required, result, success in (
                    ("success", "false", "skipped", True),
                    ("success", "true", "success", True),
                    ("success", "true", "failure", False),
                    ("success", "true", "cancelled", False),
                    ("failure", "false", "skipped", False),
                    ("success", "", "skipped", False)):
                with self.subTest(selected=selected, required=required, result=result):
                    process = subprocess.run(["bash", "-c", textwrap.dedent(gate)],
                                             env={**os.environ, "SELECT_RESULT": selected,
                                                  "BUILD_REQUIRED": required, "BUILD_RESULT": result},
                                             capture_output=True, text=True)
                    self.assertEqual(process.returncode == 0, success, process.stderr)

    def test_build_rejects_root_lakefile_lean_before_selection(self):
        workflow = (SOURCE / ".github/workflows/build.yml").read_text()
        selector = workflow.split("          python3 - <<'PY'\n", 1)[1].split("          PY\n", 1)[0]
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lakefile.toml").touch()
            (root / "lakefile.lean").touch()
            output = root / "output"
            for event in ("pull_request", "push", "workflow_dispatch"):
                with self.subTest(event=event):
                    process = subprocess.run(
                        [sys.executable, "-c", textwrap.dedent(selector)], cwd=root,
                        env={**os.environ, "EVENT_NAME": event, "GITHUB_OUTPUT": str(output)},
                        capture_output=True, text=True,
                    )
                    self.assertNotEqual(process.returncode, 0)
                    self.assertIn("Root lakefile.lean is unsupported. Use lakefile.toml instead.", process.stderr)
                    self.assertFalse(output.exists())

    def test_git_rename_out_of_verification_routes_through_build(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for source in ("before/verification/Consumer.lean", "after/docs/Consumer.lean"):
                path = root / source
                path.parent.mkdir(parents=True)
                path.write_text("def exampleValue : Nat := 0\n")
            output = root / "output"
            for workflow, event, expected in (
                    ("build", "pull_request", "build=true\n"),
            ):
                with self.subTest(workflow=workflow):
                    text = (SOURCE / f".github/workflows/{workflow}.yml").read_text()
                    selector = text.split("          python3 - <<'PY'\n", 1)[1].split("          PY\n", 1)[0]
                    ref_count = 1 if event == "pull_request" else 2

                    def diff(args):
                        # Run Git's real diff with two directory trees in place of two commits.
                        result = subprocess.run(
                            [*args[:2], "--no-index", *args[2:-ref_count], "before", "after"],
                            cwd=root, capture_output=True,
                        )
                        self.assertEqual(result.returncode, 1, result.stderr)
                        if workflow == "build":
                            self.assertTrue(result.stdout.startswith(b"R100\0"), result.stdout)
                        return b"\0".join(field.removeprefix(b"before/").removeprefix(b"after/")
                                           for field in result.stdout.split(b"\0"))

                    output.write_text("")
                    with patch.dict(os.environ, {
                        "EVENT_NAME": event, "BASE_SHA": "base", "BEFORE": "before",
                        "AFTER": "after", "GITHUB_OUTPUT": str(output),
                    }), patch.object(subprocess, "check_output", side_effect=diff):
                        exec(compile(textwrap.dedent(selector), f"{workflow}-selector", "exec"), {})
                    self.assertEqual(output.read_text(), expected)

    def test_lake_restores_missing_private_part_in_a_persistent_build(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / "lake-project"
            root.mkdir()
            shutil.copyfile(SOURCE / "lean-toolchain", root / "lean-toolchain")
            (root / "lakefile.toml").write_text(
                'name = "Fixture"\nplatformIndependent = true\n'
                '[[lean_lib]]\nname = "Fixture"\nrequiresModuleSystem = true\n')
            (root / "Fixture.lean").write_text("module\npublic theorem sample : True := trivial\n")
            env = {key: value for key, value in os.environ.items()
                   if key not in {"ELAN_TOOLCHAIN", "LAKE_CONFIG", "LAKE_PKG_URL_MAP"}}
            env.update(LAKE_CACHE_DIR=str(root / "lake-cache"),
                       LAKE_ARTIFACT_CACHE="true", LAKE_RESTORE_ARTIFACTS="false", LEAN_NUM_THREADS="2")

            def lake(*args):
                result = subprocess.run(["lake", *args], cwd=root, env=env,
                                        capture_output=True, text=True, timeout=90)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

            lake("build", "Fixture", "-o", "outputs.jsonl")
            env.pop("LAKE_ARTIFACT_CACHE")
            env["LAKE_RESTORE_ARTIFACTS"] = "true"
            lake("--no-build", "build", "Fixture")
            public = root / ".lake/build/lib/lean/Fixture.olean"
            private = public.with_suffix(".olean.private")
            expected = private.read_bytes()
            self.assertTrue(public.is_file())
            private.rename(root / "previous.olean.private")
            lake("--no-build", "build", "Fixture")
            self.assertEqual(private.read_bytes(), expected)
            self.assertTrue(public.with_suffix(".olean.server").is_file())


if __name__ == "__main__":
    unittest.main()
