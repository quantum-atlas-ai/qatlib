"""Regression contracts for the actual Lean Build and R2 compiled-artifact gates.
No DocGen, dependency graph or documentation snapshots are imported or run.
"""
from __future__ import annotations
import ast
import hashlib
import json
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

class CacheDownloadTests(unittest.TestCase):
    """Exercise the exact inline code without network access or credentials."""

    def setUp(self):
        workflow = (SOURCE / ".github/workflows/publish-cache.yml").read_text()
        step = workflow.split("      - name: Download delta cache bundle from Build workflow\n", 1)[1]
        code = textwrap.dedent(step.split("<<'PY'\n", 1)[1].split("          PY\n", 1)[0])
        self.api = {"__name__": "read_only_fixture"}
        exec(compile(code, "publish-cache.yml", "exec"), self.api)
        self.root = self.enterContext(tempfile.TemporaryDirectory())
        self.out = Path(self.root) / "archive.zip"

    def test_retry_only_failed_ranges_and_refresh_expired_location(self):
        import io
        import urllib.error
        from collections import Counter
        urls, events = [], Counter()
        data = b"abcdefghij"
        digest = "sha256:" + hashlib.sha256(data).hexdigest()

        def response(url, headers):
            if url.startswith("https://api.github.com/"):
                self.assertEqual(headers, {"Authorization": "Bearer test-only"})
                # Refresh once after an expired download link.
                address = "https://fixture.blob.core.windows.net/zip/" + str(len(urls))
                urls.append(address)
                raise urllib.error.HTTPError(url, 302, "", {"Location": address}, io.BytesIO())
            self.assertIn(url, urls)
            self.assertNotIn("Authorization", headers)
            pair = headers["Range"].removeprefix("bytes=")
            events[pair] += 1
            if pair == "4-7" and events[pair] == 1:
                raise urllib.error.HTTPError(url, 403, "", {}, io.BytesIO())
            a, b = map(int, pair.split("-"))
            result = io.BytesIO(data[a:b + 1])
            result.status = 206
            result.headers = {"Content-Range": f"bytes {pair}/{len(data)}"}
            return result
        self.api["request"] = response
        loc = self.api["Location"]("https://api.github.com/repos/test/code", "test-only", 1)
        with patch("time.sleep"):
            self.api["fetch"](loc, len(data), digest, self.out, block=4, workers=2)
        self.assertEqual(self.out.read_bytes(), data)
        self.assertEqual(events, {"0-3": 1, "4-7": 2, "8-9": 1})
        self.assertEqual(len(urls), 2)

    def test_reject_wrong_digest_or_mislabeled_ranges(self):
        import io
        for i, (status, content_range, message) in enumerate([
                (200, "bytes 0-2/3", "range"), (206, "bytes 0-1/3", "range"),
                (206, "bytes 0-2/3", "digest")]):
            result = io.BytesIO(b"abc")
            result.status = status
            result.headers = {"Content-Range": content_range}
            self.api["request"] = lambda *args: result
            with self.assertRaisesRegex(ValueError, message):
                self.api["fetch"]({}, 3, "sha256:" + "0"*64, Path(self.root)/str(i))

    def test_reject_ambiguous_member_paths_and_incomplete_archives(self):
        import zipfile
        dest = Path(self.root) / "stage"
        for additional in ("../wrong", "evil.py", "bin/name", "not-an-archive.ltar", None):
            with zipfile.ZipFile(self.out, "w") as z:
                z.writestr("metadata.json", "{}")
                if additional:
                    z.writestr("full-outputs.jsonl", "")
                    z.writestr(additional, "bad")
            with self.assertRaises(ValueError):
                self.api["unpack"](self.out, dest)
            self.assertFalse(dest.exists())
        with zipfile.ZipFile(self.out, "w") as z:
            for name in ("metadata.json", "full-outputs.jsonl", "outputs.jsonl", "a"*16+".ltar"):
                z.writestr(name, "data")
        self.assertEqual(self.api["unpack"](self.out, dest), 4)

    def test_require_exact_producer_and_archive_digest(self):
        import io
        rev = "c"*40
        record = dict(name="qatlib-cache-delta-" + rev, expired=False, digest="sha256:" + "a"*64,
                      id=1, size_in_bytes=3, workflow_run=dict(id=20, head_sha=rev))
        for change in ({"workflow_run": dict(id=19, head_sha=rev)}, {"expired": True},
                       {"name": "other"}, {"digest": ""}, {"size_in_bytes": 0}):
            meta = dict(total_count=1, artifacts=[{**record, **change}])
            self.api["request"] = lambda *args: io.BytesIO(json.dumps(meta).encode())
            with self.assertRaises(ValueError):
                self.api["archive_info"]("https://api.github.com/repos/test/code", "test-only", 20, rev)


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

    def test_build_streams_and_preserves_diagnostics_without_masking_lake_failure(self):
        workflow = (SOURCE / ".github/workflows/build.yml").read_text()
        step = workflow.split("      - name: Materialize cached artifacts and build Qatlib incrementally\n", 1)[1]
        command = textwrap.dedent(step.split("        run: |\n", 1)[1].split("\n      - name:", 1)[0])
        lake = """#!/bin/sh
if [ "$1" = --fail-fast ]; then
  echo "NO_BUILD_STDOUT"
  echo "NO_BUILD_STDERR" >&2
  exit "$NO_BUILD_EXIT"
fi
echo "BUILD_STDOUT"
echo "BUILD_STDERR" >&2
printf '"fixture"\\n' > .lake/outputs.jsonl
exit "$BUILD_EXIT"
"""
        for hit, nobuild_status, build_status, expected in (
            ("exact", 0, 0, 0), ("exact", 7, 0, 0),
            ("none", 0, 9, 1), ("exact", 7, 9, 1),
        ):
            with self.subTest(hit=hit, nobuild=nobuild_status, build=build_status), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                (root / "lake").write_text(lake)
                (root / "lake").chmod(0o755)
                (root / "mapping.jsonl").write_text('"fixture"\n')
                (root / "scripts").mkdir()
                (root / "scripts/complete_outputs.py").write_text(
                    "from pathlib import Path\n"
                    "assert Path('.lake/outputs.jsonl').is_file()\n"
                    "Path('complete-called').touch()\n"
                )
                script = (command.replace("${{ steps.check_r2.outputs.hit_kind }}", hit)
                          .replace("${{ steps.check_r2.outputs.found }}", "true" if hit == "exact" else "false")
                          .replace("${{ steps.check_r2.outputs.mapping }}", str(root / "mapping.jsonl")))
                env = {**os.environ, "PATH": directory + os.pathsep + os.environ["PATH"],
                       "RUNNER_TEMP": directory, "GITHUB_WORKSPACE": directory,
                       "LAKE_CACHE_DIR": str(root / "cache"),
                       "NO_BUILD_EXIT": str(nobuild_status), "BUILD_EXIT": str(build_status)}
                run = subprocess.run(["bash", "-c", script], cwd=root, env=env, capture_output=True, text=True)
                self.assertEqual(run.returncode, expected, run.stdout + run.stderr)
                self.assertEqual((root / "complete-called").exists(), expected == 0)
                if hit == "exact":
                    for marker in ("NO_BUILD_STDOUT", "NO_BUILD_STDERR"):
                        self.assertIn(marker, run.stdout)
                        self.assertIn(marker, (root / "nobuild.log").read_text())
                if hit != "exact" or nobuild_status:
                    for marker in ("BUILD_STDOUT", "BUILD_STDERR"):
                        self.assertIn(marker, run.stdout)
                        self.assertIn(marker, (root / "build.log").read_text())
        diagnostic = workflow.split("      - name: Preserve complete compilation diagnostics on failure", 1)[1].split("\n      - name:", 1)[0]
        self.assertIn("${{ runner.temp }}/nobuild.log", diagnostic)
        self.assertIn("${{ runner.temp }}/build.log", diagnostic)

    def test_selector_covers_all_build_triggers(self):
        build = (SOURCE / ".github/workflows/build.yml").read_text()
        paths = build.split("paths: &build-paths\n", 1)[1].split("  pull_request:", 1)[0]
        expected = [line.split("'", 2)[1] for line in paths.splitlines() if "- '" in line]
        build_selector = build.split("          patterns = ", 1)[1].split("          build = True", 1)[0]
        self.assertEqual(set(ast.literal_eval(build_selector.strip())), set(expected))

    def test_candidate_dispatch_pins_exact_same_repository_branch(self):
        workflow = (SOURCE / ".github/workflows/build.yml").read_text()
        step = workflow.split("      - name: Verify and pin the optional cache candidate\n", 1)[1]
        command = step.split("        run: |\n", 1)[1]
        command = textwrap.dedent(command.split("\n        env:\n", 1)[0])
        main_sha = "1" * 40
        candidate_sha = "2" * 40
        git = """#!/bin/sh
if [ "$1" = rev-parse ] && [ "$2" = HEAD ] && [ $# -eq 2 ]; then
  printf '%s\\n' "$MAIN_SHA"
elif [ "$1" = rev-parse ] && [ "$2" = --verify ]; then
  printf '%s\\n' "$RESOLVED_SHA"
elif [ "$1" = checkout ]; then
  printf 'checkout %s\\n' "$CANDIDATE_SHA"
else
  exit 70
fi
"""
        cases = (
            ("push", "refs/heads/main", "", "", "success", "target_sha=" + main_sha),
            ("workflow_dispatch", "refs/heads/main", "next/candidate", candidate_sha,
             "success", "target_sha=" + candidate_sha),
            ("workflow_dispatch", "refs/heads/main", "feature/candidate", candidate_sha,
             "candidate_ref must be a same-repository next/* branch", None),
            ("workflow_dispatch", "refs/heads/main", "next/candidate", "not-a-sha",
             "candidate_sha must be an exact 40-character lowercase SHA", None),
            ("workflow_dispatch", "refs/heads/main", "next/candidate", "",
             "Both candidate_ref and candidate_sha are required", None),
            ("workflow_dispatch", "refs/heads/next/candidate", "next/candidate", candidate_sha,
             "Candidate cache inputs require workflow_dispatch on refs/heads/main", None),
            ("push", "refs/heads/main", "next/candidate", candidate_sha,
             "Candidate cache inputs require workflow_dispatch on refs/heads/main", None),
            ("workflow_dispatch", "refs/heads/main", "next/candidate", candidate_sha,
             "candidate_ref does not point to candidate_sha", None),
        )
        for event, ref, candidate_ref, candidate_sha, expected, output in cases:
            with self.subTest(event=event, ref=ref, candidate_ref=candidate_ref,
                              candidate_sha=candidate_sha), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                (root / "git").write_text(git)
                (root / "git").chmod(0o755)
                result_path = root / "output"
                environment = {
                    "PATH": directory + os.pathsep + os.environ["PATH"],
                    "EVENT_NAME": event,
                    "GITHUB_REF": ref,
                    "GITHUB_OUTPUT": str(result_path),
                    "GITHUB_ENV": str(root / "env"),
                    "MAIN_SHA": main_sha,
                    "RESOLVED_SHA": candidate_sha if expected.startswith("success") else main_sha,
                    "CANDIDATE_REF": candidate_ref,
                    "CANDIDATE_SHA": candidate_sha,
                }
                process = subprocess.run(["bash", "-c", command], cwd=root, env=environment,
                                         capture_output=True, text=True)
                self.assertEqual(process.returncode == 0, expected.startswith("success"),
                                 process.stdout + process.stderr)
                if output is None:
                    self.assertIn(expected, process.stdout + process.stderr)
                else:
                    self.assertIn(output, result_path.read_text())

        check_r2 = workflow.split("      - name: Compute cache path and find a read-only R2 mapping candidate\n", 1)[1]
        self.assertIn('TARGET_SHA="${{ steps.pin_target.outputs.target_sha }}"', check_r2)
        self.assertNotIn('${{ github.sha }}.jsonl', check_r2)
        self.assertIn('name: qatlib-cache-delta-${{ github.sha }}', workflow)
        self.assertIn('"target_sha": target_sha', workflow)
        self.assertIn('"producer_sha": producer_sha', workflow)
        self.assertIn('REPO_SLUG="quantum-atlas-ai/qatlib"', workflow)

    def test_cache_metadata_and_target_validation_reject_forged_bundles(self):
        cache = (SOURCE / ".github/workflows/publish-cache.yml").read_text()
        metadata_step = cache.split("      - name: Read and validate delta cache metadata\n", 1)[1]
        metadata_python = textwrap.dedent(
            metadata_step.split("<<'PY'\n", 1)[1].split("          PY\n", 1)[0]
        )
        target_step = cache.split("      - name: Validate target source and producer checkout\n", 1)[1]
        target_python = textwrap.dedent(
            target_step.split("<<'PY'\n", 1)[1].split("          PY\n", 1)[0]
        )
        producer_sha = "3" * 40
        target_sha = "4" * 40
        target_tree = "5" * 40
        input_tree = "6" * 64
        outputs = b'["version", ["hash", "artifact.ltar"]]\n'
        outputs_sha256 = hashlib.sha256(outputs).hexdigest()
        base_metadata = {
            "target_sha": target_sha,
            "producer_sha": producer_sha,
            "tree": target_tree,
            "outputs_sha256": outputs_sha256,
            "scope": "quantum-atlas-ai/qatlib/tc/lean---4.35.0",
            "input_tree": input_tree,
            "has_delta": True,
        }
        metadata_cases = {
            "producer": {**base_metadata, "producer_sha": "7" * 40},
            "target": {**base_metadata, "target_sha": "not-a-sha"},
            "tree": {**base_metadata, "tree": "not-a-tree"},
            "outputs": {**base_metadata, "outputs_sha256": "0" * 64},
            "scope": {**base_metadata, "scope": "example/repo/tc/lean\nEVIL=true"},
            "legacy": {key: value for key, value in base_metadata.items()
                       if key not in {"target_sha", "producer_sha", "tree"}},
        }
        for label, metadata in metadata_cases.items():
            with self.subTest(metadata=label), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                staging = root / "cache-staging"
                staging.mkdir()
                (staging / "full-outputs.jsonl").write_bytes(outputs)
                (staging / "metadata.json").write_text(json.dumps(metadata))
                environment = root / "github.env"
                output = root / "github.output"
                process = subprocess.run(
                    [sys.executable, "-c", metadata_python, producer_sha,
                     str(environment), str(output)],
                    cwd=root, capture_output=True, text=True,
                )
                self.assertNotEqual(process.returncode, 0, process.stdout + process.stderr)

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            staging = root / "cache-staging"
            staging.mkdir()
            (staging / "full-outputs.jsonl").write_bytes(outputs)
            (staging / "metadata.json").write_text(json.dumps(base_metadata))
            environment = root / "github.env"
            output = root / "github.output"
            process = subprocess.run(
                [sys.executable, "-c", metadata_python, producer_sha,
                 str(environment), str(output)],
                cwd=root, capture_output=True, text=True,
            )
            self.assertEqual(process.returncode, 0, process.stderr)
            self.assertIn("target_sha=" + target_sha, output.read_text())
            self.assertIn("has_delta=true", output.read_text())

        git = """#!/bin/sh
if [ "$1" = rev-parse ] && [ "$2" = HEAD ] && [ $# -eq 2 ]; then
  printf '%s\\n' "$ACTUAL_TARGET_SHA"
elif [ "$1" = rev-parse ] && [ "$2" = 'HEAD^{tree}' ]; then
  printf '%s\\n' "$ACTUAL_TARGET_TREE"
elif [ "$1" = -C ] && [ "$3" = rev-parse ] && [ "$4" = HEAD ]; then
  printf '%s\\n' "$ACTUAL_PRODUCER_SHA"
elif [ "$1" = rev-parse ]; then
  printf '%s\\n' "$INPUT_OBJECT_1" "$INPUT_OBJECT_2" "$INPUT_OBJECT_3" "$INPUT_OBJECT_4" "$INPUT_OBJECT_5"
else
  exit 70
fi
"""
        input_objects = [character * 40 for character in "89abc"]
        expected_input_tree = hashlib.sha256(
            ("".join(value + "\n" for value in input_objects)).encode()
        ).hexdigest()
        target_environment = {
            "PATH": os.environ["PATH"],
            "GITHUB_REPOSITORY": "example/repo",
            "TARGET_SHA": target_sha,
            "PRODUCER_SHA": producer_sha,
            "TARGET_TREE": target_tree,
            "CACHE_SCOPE": "quantum-atlas-ai/qatlib/tc/lean---4.35.0",
            "INPUT_TREE": expected_input_tree,
            "OUTPUTS_SHA256": outputs_sha256,
        }
        target_cases = {
            "sha": {"TARGET_SHA": "a" * 40},
            "tree": {"TARGET_TREE": "b" * 40},
            "producer": {"PRODUCER_SHA": "c" * 40},
            "scope": {"CACHE_SCOPE": "other/repo/tc/lean--4.35.0"},
            "input": {"INPUT_TREE": "d" * 64},
            "outputs": {"OUTPUTS_SHA256": "e" * 64},
        }
        for label, changes in target_cases.items():
            with self.subTest(target=label), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                (root / "git").write_text(git)
                (root / "git").chmod(0o755)
                (root / "lean-toolchain").write_text("lean:4.35.0\n")
                (root / "cache-staging").mkdir()
                (root / "cache-staging" / "full-outputs.jsonl").write_bytes(outputs)
                producer = root / "producer-workflow" / ".github" / "workflows"
                producer.mkdir(parents=True)
                (producer / "build.yml").write_text("name: Build\n")
                (root / "producer-workflow/lake-cache.toml").write_text("")
                output = root / "github.output"
                environment = {**target_environment, **changes, "GITHUB_OUTPUT": str(output), "RUNNER_TEMP": str(root),
                               "PATH": directory + os.pathsep + os.environ["PATH"]}
                environment.update(ACTUAL_TARGET_SHA=target_sha, ACTUAL_TARGET_TREE=target_tree,
                                   ACTUAL_PRODUCER_SHA=producer_sha)
                environment.update({f"INPUT_OBJECT_{index}": value
                                    for index, value in enumerate(input_objects, start=1)})
                process = subprocess.run([sys.executable, "-c", target_python, str(output)],
                                         cwd=root, env=environment,
                                         capture_output=True, text=True)
                self.assertNotEqual(process.returncode, 0, process.stdout + process.stderr)

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "git").write_text(git)
            (root / "git").chmod(0o755)
            (root / "lean-toolchain").write_text("lean:4.35.0\n")
            (root / "cache-staging").mkdir()
            (root / "cache-staging" / "full-outputs.jsonl").write_bytes(outputs)
            producer = root / "producer-workflow" / ".github" / "workflows"
            producer.mkdir(parents=True)
            (producer / "build.yml").write_text("name: Build\n")
            (root / "producer-workflow/lake-cache.toml").write_text("")
            output = root / "github.output"
            environment = {**target_environment, "GITHUB_OUTPUT": str(output), "RUNNER_TEMP": str(root),
                           "PATH": directory + os.pathsep + os.environ["PATH"]}
            environment.update(ACTUAL_TARGET_SHA=target_sha, ACTUAL_TARGET_TREE=target_tree,
                               ACTUAL_PRODUCER_SHA=producer_sha)
            environment.update({f"INPUT_OBJECT_{index}": value
                                for index, value in enumerate(input_objects, start=1)})
            process = subprocess.run([sys.executable, "-c", target_python, str(output)],
                                     cwd=root, env=environment,
                                     capture_output=True, text=True)
            self.assertEqual(process.returncode, 0, process.stderr)
            self.assertIn("target_sha=" + target_sha, output.read_text())
            self.assertIn("input_tree=" + expected_input_tree, output.read_text())

            self.assertIn("producer_dir=producer-workflow", output.read_text().splitlines())
            directory_output = "${{ steps.target.outputs.producer_dir }}"
            self.assertIn("working-directory: " + directory_output, cache)
            self.assertIn("LAKE_CONFIG: ${{ github.workspace }}/" + directory_output + "/lake-cache.toml", cache)

            # For an exact self-publication the verified target must supply
            # the workflow. Never accept an unrelated producer directory.
            self.assertIn("if: steps.metadata.outputs.target_sha != github.event.workflow_run.head_sha", cache)
            environment["PRODUCER_SHA"] = target_sha
            workflow = root / ".github/workflows/build.yml"
            for phase in ("missing workflow", "missing configuration", "ready"):
                output.write_text("")
                if phase == "missing configuration":
                    workflow.parent.mkdir(parents=True)
                    workflow.write_text("name: Build\n")
                if phase == "ready":
                    (root / "lake-cache.toml").write_text("")
                process = subprocess.run([sys.executable, "-c", target_python, str(output)],
                                         cwd=root, env=environment, capture_output=True, text=True)
                self.assertEqual(process.returncode == 0, phase == "ready", process.stderr)
            self.assertIn("producer_dir=.", output.read_text().splitlines())
            environment["ACTUAL_TARGET_SHA"] = producer_sha
            process = subprocess.run([sys.executable, "-c", target_python, str(output)],
                                     cwd=root, env=environment, capture_output=True, text=True)
            self.assertNotEqual(process.returncode, 0)

    def test_release_upload_retries_keep_the_verified_bundle_and_require_a_receipt(self):
        workflow = (SOURCE / ".github/workflows/build.yml").read_text()
        for name in ("registry", "delta", "receipt"):
            with self.subTest(name=name):
                first = workflow.split(f"        id: upload_{name}\n", 1)[1].split("\n\n", 1)[0]
                retry = workflow.split(f"        id: upload_{name}_retry\n", 1)[1].split("\n\n", 1)[0]
                self.assertIn("continue-on-error: true", first)
                self.assertIn("if-no-files-found: error", first)
                self.assertIn(f"with: &{name}_artifact", first)
                self.assertIn(f"if: steps.upload_{name}.outcome == 'failure'", retry)
                self.assertIn(f"with: *{name}_artifact", retry)
                for step in (first, retry):
                    self.assertIn("uses: actions/upload-artifact@v4", step)
                    self.assertNotIn("overwrite:", step)
                self.assertNotIn("continue-on-error", retry)
                confirm = workflow.split(f"      - name: Confirm the {name} upload\n", 1)[1].split("\n\n", 1)[0]
                self.assertIn(f"if: steps.upload_{name}.outcome != 'skipped'", confirm)
                self.assertIn(f"steps.upload_{name}.outputs.artifact-id", confirm)
                self.assertIn(f"steps.upload_{name}_retry.outputs.artifact-id", confirm)
                script = textwrap.dedent(confirm.split("run: |", 1)[1])
                for result, ok in [("12345", True), ("", False), ("0", False), ("abc", False)]:
                    run = subprocess.run(["bash", "-ec", script], env={"ARTIFACT_ID": result}, timeout=10)
                    self.assertEqual(run.returncode == 0, ok)

    def test_cache_publication_gate_requires_key_and_verifies_all_mappings(self):
        cache = (SOURCE / ".github/workflows/publish-cache.yml").read_text()
        condition = cache.split("    if: >-\n", 1)[1].split("    runs-on:", 1)[0]
        for trusted in (
                "github.event.workflow_run.conclusion == 'success'",
                "github.event.workflow_run.head_branch == 'main'",
                "github.event.workflow_run.head_repository.full_name == github.repository"):
            self.assertIn(trusted, condition)
        self.assertNotIn("github.event.workflow_run.event == 'pull_request'", condition)

        key_step = cache.split("      - name: Require LAKE_CACHE_KEY for cache publication\n", 1)[1]
        key_command = textwrap.dedent(key_step.split("        run: |\n", 1)[1].split("\n      - name:", 1)[0])
        process = subprocess.run(["bash", "-c", key_command],
                                 env={**os.environ, "LAKE_CACHE_KEY_RAW": ""},
                                 capture_output=True, text=True)
        self.assertNotEqual(process.returncode, 0)
        self.assertIn("LAKE_CACHE_KEY is required", process.stdout + process.stderr)
        self.assertNotIn("has_key=false", cache)

        download = cache.split("      - name: Download delta cache bundle from Build workflow\n", 1)[1]
        download = download.split("\n      - name:", 1)[0]
        self.assertIn("BUILD_REVISION: ${{ github.event.workflow_run.head_sha }}", download)
        self.assertIn("BUILD_RUN: ${{ github.event.workflow_run.id }}", download)
        self.assertIn('name = "qatlib-cache-delta-" + revision', download)
        self.assertIn('Path(os.environ["RUNNER_TEMP"]) / "cache-staging"', download)
        self.assertIn('ARTIFACT_TOKEN: ${{ github.token }}', download)
        self.assertNotIn("LAKE_CACHE_KEY", download)
        self.assertNotIn("actions/checkout", download)
        self.assertIn('item["workflow_run"]["head_sha"] == revision', download)

        publish = cache.split("      - name: Publish delta artifacts and full revision manifest to Cloudflare R2\n", 1)[1]
        self.assertIn("put_and_verify_mapping \"$object\"", publish)
        self.assertIn("put_and_verify_mapping \"$TARGET_SHA.jsonl\"", publish)
        self.assertIn("put_and_verify_mapping \"inputs/$INPUT_TREE.jsonl\"", publish)
        self.assertIn("-X PUT", publish)
        self.assertIn("cmp \"$STAGING/full-outputs.jsonl\" \"$readback\"", publish)
        self.assertIn("R2 readback verified", publish)
        self.assertIn("Input tree digest", publish)
        self.assertIn('REPO_SLUG="quantum-atlas-ai/qatlib"', publish)
        self.assertNotIn("python3 scripts/", cache)
        self.assertNotIn("bash scripts/", cache)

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
                    (b"M\0verification/QatlibTests/PublicModuleInterface.lean\0", False),
                    (b"A\0verification/QatlibTests/NewConsumer.lean\0", False),
                    (b"M\0verification/QatlibTests.lean\0", False),
                    (b"M\0docbuild/lakefile.toml\0", False),
                    (b"M\0scripts/docs_cache.py\0", False),
                    (b"R100\0Qatlib/Example.lean\0docs/Example.lean\0", True),
                    (b"R095\0docs/Example.lean\0Qatlib/Example.lean\0", True),
                    (b"R100\0README.md\0docs/new\nname.md\0", False),
                    (b"C100\0docs/Example.lean\0verification/Example.lean\0", False),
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

    def test_client_only_staging_pr_runs_lint_without_a_mathematical_rebuild(self):
        workflow = (SOURCE / ".github/workflows/build.yml").read_text()
        selector = workflow.split("          python3 - <<'PY'\n", 1)[1].split("          PY\n", 1)[0]
        clients = b"M\0scripts/get_cache.lean\0M\0scripts/QatlibCache.lean\0M\0.github/workflows/publish-cache.yml\0"
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "output"
            for repo, event, extra, required in (
                    ("qatlib-staging", "pull_request", b"", False),
                    ("qatlib-staging", "pull_request", b"D\0Qatlib/A.lean\0", True),
                    ("qatlib-staging", "pull_request", b"M\0scripts/audit.lean\0", True),
                    ("qatlib-staging", "pull_request", b"M\0.github/workflows/build.yml\0", True),
                    ("qatlib-staging", "pull_request", b"M\0lake-manifest.json\0", True),
                    ("qatlib-staging", "pull_request", b"R100\0Qatlib/A.lean\0scripts/get_cache.lean\0", True),
                    ("qatlib-staging", "workflow_dispatch", b"", True),
                    ("qatlib-staging", "push", b"", True),
                    ("qatlib", "pull_request", b"", True)):
                with self.subTest(repo=repo, event=event, extra=extra), patch.dict(os.environ, {
                        "GITHUB_REPOSITORY": "quantum-atlas-ai/"+repo,
                        "EVENT_NAME": event, "BASE_SHA": "base", "GITHUB_OUTPUT": str(output)}), \
                        patch.object(subprocess, "check_output", return_value=clients+extra):
                    output.write_text("")
                    exec(compile(textwrap.dedent(selector), "build-selector", "exec"), {})
                    self.assertEqual(output.read_text(), f"build={str(required).lower()}\n")
        lint = (SOURCE / ".github/workflows/lint.yml").read_text()
        for command in ("lake build get_cache", "scripts/test_get_cache.py",
                        "scripts/test_cache_entry.py", "scripts/test_build_contracts.py"):
            self.assertIn(command, lint)
        for job in (workflow.split("  compile:\n",1)[0],lint):
            self.assertIn("clean: false", job)
            self.assertIn("git clean -ffdxq -e /.lake/", job)
            self.assertIn("test ! -L .lake", job)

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

    def test_git_rename_out_of_verification_does_not_route_through_build(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for source in ("before/verification/Consumer.lean", "after/docs/Consumer.lean"):
                path = root / source
                path.parent.mkdir(parents=True)
                path.write_text("def exampleValue : Nat := 0\n")
            output = root / "output"
            for workflow, event, expected in (
                    ("build", "pull_request", "build=false\n"),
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
