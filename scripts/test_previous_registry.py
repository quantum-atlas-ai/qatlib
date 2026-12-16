import copy
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile
import textwrap
import json
import shutil
import unittest
from unittest.mock import patch

import previous_registry as p
import test_verification_receipt as fixture_module


class PreviousRegistryAdmissionTest(unittest.TestCase):
    def setUp(self):
        self.run_id = "12345"
        self.revision = "a" * 40
        self.digest = "b" * 64
        self.run = {
            "id": int(self.run_id), "head_sha": self.revision, "head_branch": "main",
            "event": "workflow_dispatch", "status": "completed", "conclusion": "success",
            "path": p.WORKFLOW, "head_repository": {"full_name": p.REPO},
            "repository": {"full_name": p.REPO}, "run_attempt": 2,
        }
        self.artifact = {"artifacts": [{
            "id": 987, "name": "qatlib-verified-registry-" + self.revision, "expired": False,
            "digest": "sha256:" + self.digest,
            "workflow_run": {"id": int(self.run_id), "head_sha": self.revision, "head_branch": "main"},
        }]}

    def test_admit_pins_producer_and_manifest(self):
        with patch.object(p, "get_json", side_effect=[self.run, self.artifact]) as get:
            result = p.admit(self.run_id, self.revision, self.digest)
        self.assertEqual(result["producer"]["run_attempt"], "2")
        self.assertEqual(result["manifest_sha256"], self.digest)
        self.assertEqual(result["artifact_id"], 987)
        self.assertEqual(get.call_count, 2)

    def test_reject_noncanonical_and_unsuccessful_runs(self):
        for key, value in {
            "head_sha": "c" * 40, "head_branch": "feature", "event": "pull_request",
            "status": "in_progress", "conclusion": "failure", "path": ".github/workflows/other.yml",
            "head_repository": {"full_name": "example/fork"}, "repository": {"full_name": "example/fork"},
            "run_attempt": 0,
        }.items():
            with self.subTest(key=key), self.assertRaises(ValueError):
                p.check_run({**self.run, key: value}, self.run_id, self.revision)

    def test_reject_expired_duplicate_or_wrong_artifact(self):
        for key, value in {"expired": True, "digest": None, "workflow_run": {"id": 99},
                           "name": "unrelated", "id": 0}.items():
            with self.subTest(key=key), self.assertRaises(ValueError):
                data = copy.deepcopy(self.artifact)
                data["artifacts"][0][key] = value
                p.check_artifact(data, self.run_id, self.revision)
        with self.assertRaises(ValueError):
            p.check_artifact({"artifacts": self.artifact["artifacts"] * 2}, self.run_id, self.revision)

    def test_prior_registry_binding_requires_exact_historical_source_and_manifest(self):
        fixture = fixture_module.VerificationReceiptTests()
        fixture.setUp()
        self.addCleanup(fixture.doCleanups)
        v = p.receipts
        revision = fixture.git("rev-parse", "HEAD")
        producer = p.check_run({**self.run, "head_sha": revision}, self.run_id, revision)
        artifact = fixture.root / "artifact"
        artifact.mkdir()
        receipt = v.make_receipt(fixture.identity, fixture.platform, producer, fixture.outputs,
                                 fixture.modules, fixture.audit, fixture.gates)
        (artifact / "unsigned-evidence.json").write_bytes(v.canonical(receipt))
        (artifact / "producer.json").write_bytes(v.canonical(producer))
        (artifact / "platform.json").write_bytes(v.canonical(fixture.platform))
        shutil.copyfile(fixture.outputs, artifact / "full-outputs.jsonl")
        decl = artifact / "declarations.jsonl"
        decl.write_text("fixture row\n")
        leaf = next(row for row in fixture.modules if row["module"] != "Qatlib")
        manifest = {
            "format": "qatlib-metadata.declarations.v1", "namespace": "Qatlib",
            "commit": revision, "toolchain": fixture.identity["toolchain"],
            "declarations_file": decl.name, "declarations_sha256": v.file_digest(decl),
            "modules": [{"file": leaf["path"], "module": leaf["module"], "dep_hash": leaf["dep_hash"],
                         "source_sha256": leaf["source_sha256"], "artifacts": leaf["compiled"],
                         "declaration_count": 1}],
            "declaration_count": 1,
        }
        sidecar = artifact / "declarations.manifest.json"
        sidecar.write_bytes(v.canonical(manifest))
        binding = v.bind_registry(artifact / "unsigned-evidence.json", decl, sidecar)
        (artifact / "registry-binding.json").write_bytes(v.canonical(binding))
        expected = {"producer": producer, "manifest_sha256": v.file_digest(sidecar)}
        self.assertEqual(p.validate_snapshot(fixture.repo, fixture.repo, expected, artifact), binding)
        with self.assertRaisesRegex(ValueError, "independently supplied digest"):
            p.validate_snapshot(fixture.repo, fixture.repo, {**expected, "manifest_sha256": "0"*64}, artifact)
        decl.write_text("tampered row\n")
        with self.assertRaisesRegex(ValueError, "registry identity"):
            p.validate_snapshot(fixture.repo, fixture.repo, expected, artifact)

    def test_input_identity_is_strict_and_all_or_nothing(self):
        for values in [("", self.revision, self.digest), (self.run_id, "main", self.digest),
                       (self.run_id, self.revision, "0123"), ("123/../x", self.revision, self.digest)]:
            with self.assertRaises(ValueError):
                p.input_identity(*values)



class ExactReuseWorkflowTest(unittest.TestCase):
    @staticmethod
    def step(title):
        data = (Path(__file__).resolve().parents[1] / ".github/workflows/build.yml").read_text()
        s = data.split("      - name: " + title + "\n", 1)[1].split("\n      - name:", 1)[0]
        return textwrap.dedent(s.split("        run: |\n", 1)[1])

    def test_checkout_timeouts_are_scoped_to_fetch_steps(self):
        data = (Path(__file__).resolve().parents[1] / ".github/workflows/build.yml").read_text()
        steps = data.split("uses: actions/checkout@v4")[1:]
        self.assertEqual(len(steps), 3)
        for checkout in steps:
            body = checkout.split("\n      - ", 1)[0]
            self.assertIn("\n        timeout-minutes: 5\n", body)
            self.assertNotIn("continue-on-error", body)
        self.assertIn("\n    timeout-minutes: 360\n", data)

    def test_notation_requires_exact_leaf_and_declaration_transfers(self):
        script = self.step("Export actual complete compiled declaration registry")
        body = script.split("<<'PY_RENDER'\n", 1)[1].split("\nPY_RENDER", 1)[0]
        env = {"hashlib":hashlib, "json":json}
        exec(body[body.index("def validate_cut("):body.index("# v2026.12.11")], env)
        validate = env["validate_cut"]
        plain = "Qatlib/Foundations/Plain.lean"
        moved = "Qatlib/Papers/A/Move.lean"
        silent = "Qatlib/Papers/A/NoTheorem.lean"
        shared = "Qatlib/Papers/A/Shared.lean"
        lone = "Qatlib/Papers/InfoLearnHKP21/Shared.lean"
        current = {plain:"a", shared:"b", lone:"c"}
        previous = {**current, moved:"d", silent:"e"}
        hints = {"A.first":moved, "A.second":shared, "B.third":lone}
        def signature(rows):
            raw = json.dumps(sorted(rows), separators=(",", ":")).encode()
            return len(rows), hashlib.sha256(raw).hexdigest()
        expected = {
            "removed": signature([moved,silent]),
            "remaining_blobs": signature(current.items()),
            "shared": signature([shared,lone]),
            "omitted_hints": signature([("A.first",moved)]),
            "remaining_hints": signature([("A.second",shared),("B.third",lone)]),
        }
        validate(list(current), hints, previous, current, expected)
        for label, old, new, owners in [
            ("omitted owner", previous, current, {**hints, "A.first":silent}),
            ("retained owner", previous, current, {**hints, "A.second":lone}),
            ("unknown hint", previous, current, {**hints, "hidden":"Outside.lean"}),
            ("unregistered leaf", previous, {**current, silent:"e"}, hints),
            ("lost shared module", previous, {plain:"a",lone:"c"}, hints),
            ("renamed empty file", {k if k!=silent else silent+"2":v for k,v in previous.items()}, current, hints),
            ("altered file", previous, {**current, shared:"edited"}, hints),
            ("added module", previous, {**current, "Qatlib/Papers/New.lean":"f"}, hints),
            ("unexpected deletion", {**previous, "Qatlib/Concepts/Keep.lean":"g"}, current, hints),
        ]:
            with self.subTest(label=label), self.assertRaises(SystemExit):
                validate(list(new),owners,old,new,expected)
        with self.assertRaises(SystemExit):
            validate([*current,plain],hints,previous,current,expected)
        self.assertIn("partition(paths, hints, 64)", body)
        self.assertIn('previous_args+=(--render-batches "$plan"', script)

    def test_grouped_previous_inputs_require_an_independent_binding(self):
        script = self.step("Verify previous registry against its exact source and audited artifacts")
        verify = script.split("<<'PY'\n", 1)[1].split("\nPY\n", 1)[0]
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder)
            binding = b'{"declarations_sha256":"fixture"}\n'
            (path / "registry-binding.json").write_bytes(binding)
            pin = hashlib.sha256(binding).hexdigest()
            for planned, supplied, accept in [
                (True, pin, True), (True, "", False), (True, "0" * 64, False),
                (False, pin, False), (False, "", True),
            ]:
                manifest = {"render_batches_sha256": "2"*64} if planned else {}
                (path / "declarations.manifest.json").write_text(json.dumps(manifest))
                result = subprocess.run([sys.executable, "-c", verify, folder],
                                        env={"PREVIOUS_BINDING_SHA256": supplied},
                                        capture_output=True, timeout=15)
                self.assertEqual(result.returncode == 0, accept, (planned, supplied, result.stderr))

    def test_exact_failure_cannot_fall_back_to_fresh_export(self):
        script = self.step("Export actual complete compiled declaration registry")
        first = script.index('if [[ -n "$PREVIOUS_BINDING_SHA256" ]]', script.index("pip install"))
        script = script[first:].replace("$" + "{{ steps.previous_registry.outputs.reuse }}", "true")
        script = script.replace("$" + "{{ inputs.preserve_notation }}", "false")
        self.assertNotIn("$" + "{{", script)
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            (root / "bin").mkdir()
            client = root / "bin/python"
            client.write_text("#!/bin/bash\necho \"$*\"\n[[ $2 == qatlib_metadata.exact_reuse ]] || exit 61\nexit \"$RESULT\"\n")
            client.chmod(0o755)
            env = dict(RUNNER_TEMP=folder, GITHUB_RUN_ID="91", GITHUB_RUN_ATTEMPT="2",
                       TARGET_SHA="b"*40, PREVIOUS_REGISTRY_SOURCE="old-source",
                       PREVIOUS_REGISTRY_COMMIT="a"*40, PREVIOUS_REGISTRY_RUN_ID="14",
                       PREVIOUS_MANIFEST_SHA256="c"*64, PREVIOUS_BINDING_SHA256="d"*64,
                       STAGING_PUBLIC_KEY="test", venv=folder, evidence=folder)
            for rc in (0, 43):
                proc = subprocess.run(["bash", "-ec", "set -uo pipefail\npython3() { echo \"$*\"; }\n" + script],
                                      cwd=root, env={**env, "RESULT":str(rc)}, text=True, capture_output=True, timeout=15)
                self.assertEqual(proc.returncode, rc, proc.stderr)
                self.assertIn("--previous-binding-sha256 " + "d"*64, proc.stdout)
                self.assertIn("--previous-manifest-sha256 " + "c"*64, proc.stdout)
                self.assertEqual("bind-registry" in proc.stdout, rc==0)
                self.assertNotIn("qatlib_metadata.declarations", proc.stdout)


if __name__ == "__main__":
    unittest.main()
