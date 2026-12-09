import copy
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


if __name__ == "__main__":
    unittest.main()
