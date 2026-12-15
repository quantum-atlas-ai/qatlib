"""Offline signed-lint tests with disposable synthetic Git and Ed25519 fixtures."""
import copy
import json
import os
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch

import public_lint as lint
import public_receipt as public
import test_public_receipt as fixtures
import verification_receipt as receipt

ROOT = Path(__file__).resolve().parents[1]
BUILD = ".github/workflows/build.yml"


class Routes(unittest.TestCase):
    def test_release_boundaries(self):
        base = "a"*40
        def pr(head="next/release", target="main", source=public.PUBLIC, repo=public.PUBLIC):
            request = {"head": {"ref": head, "repo": {"full_name": source}},
                       "base": {"ref": target, "sha": base, "repo": {"full_name": repo}}}
            return lint.release_base(repo, "pull_request", "refs/pull/5/merge", {"pull_request": request})
        self.assertEqual(pr(), base)
        self.assertEqual(pr("release/test/v1"), base)
        self.assertIsNone(pr("work/test"))
        self.assertIsNone(pr("next-other/test"))
        self.assertIsNone(pr(target="bump/test"))
        self.assertIsNone(pr(source="someone/fork"))
        self.assertIsNone(pr(repo=public.STAGE))
        self.assertEqual(lint.release_base(public.PUBLIC, "push", "refs/heads/main", {"before": base}), base)
        self.assertIsNone(lint.release_base(public.PUBLIC, "push", "refs/heads/bump/test", {}))
        self.assertIsNone(lint.release_base(public.STAGE, "push", "refs/heads/main", {}))
        self.assertIsNone(lint.release_base(public.PUBLIC, "workflow_dispatch", "refs/heads/main", {}))

    def test_paths_and_renames(self):
        def selected(data):
            with patch.object(receipt, "git", return_value=data) as git:
                result = lint.math_change(ROOT, "a"*40, "b"*40)
                self.assertIn("--no-renames", git.call_args.args)
                return result
        self.assertFalse(selected(b"README.md\0Qatlib/README.md\0docs/how.lean\0"))
        for path in ("Qatlib.lean", "Qatlib/Foo.lean", "Qatlib/A/B/C.lean", "lakefile.toml",
                     "lake-manifest.json", "lean-toolchain"):
            self.assertTrue(selected(path.encode()+b"\0README.md\0"))
        with self.assertRaises(ValueError):
            lint.math_change(ROOT, "0"*40, "b"*40)

    def test_workflow_retains_unconditional_checks(self):
        workflow = (ROOT/".github/workflows/lint.yml").read_text()
        steps = workflow.split("      - ")[1:]
        guards = [s for s in steps if "if: steps.signed_lint.outputs.reuse != 'true'" in s]
        self.assertEqual(len(guards), 6)  # mirrors, elan and four blocks of native commands
        for command in lint.NATIVE_GATE.splitlines()[1:-1]:
            self.assertTrue(any(command.strip().removesuffix(" &&") in s for s in guards))
        for item in ("git diff --check", "test_site_source.py", "test_site_typography.py",
                     "test_axiom_audit.py", "test_public_lint.py", "test_public_paper_intake.py",
                     "repository: quantum-atlas-ai/qatlib-metadata"):
            self.assertTrue(any(item in s and "if:" not in s for s in steps), item)
        signed = next(s for s in steps if "id: signed_lint" in s)
        self.assertNotIn("continue-on-error", signed)
        self.assertIn("github.event.pull_request.head.repo.full_name == github.repository", signed)
        self.assertIn("vars.QATLIB_STAGE_RECEIPT_PUBLIC_KEY", signed)
        self.assertIn("vars.QATLIB_STAGE_RECEIPT_PLATFORM", signed)
        self.assertIn("python3 -B scripts/public_lint.py", signed)
        self.assertIn(lint.NATIVE_GATE, (ROOT/BUILD).read_text())


class SignedLint(unittest.TestCase):
    def setUp(self):
        self.case = fixtures.PublicReceiptTest()
        self.case.setUp()
        self.addCleanup(self.case.doCleanups)
        self.f = f = self.case.fixture
        self.base = f.git("rev-parse", "HEAD")
        (f.repo/"lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
        (f.repo/BUILD).write_bytes((ROOT/BUILD).read_bytes())
        f.git("commit", "-qam", "synthetic native lint gate")
        self.revision = f.git("rev-parse", "HEAD")
        self.payload = copy.deepcopy(self.case.payload)
        self.payload["source"] = receipt.source_identity(f.repo, self.revision)
        self.case.resign(self.payload)
        tree = self.payload["source"]["tree"]
        url = public.RECEIPT_BASE + "/" + tree
        self.mapping_url = (lint.MAPPING_BASE + "leanprover--lean4---v4.35.0/inputs/" +
                            self.payload["source"]["input_tree"] + ".jsonl")
        self.files = {url+"/receipt.json": self.case.signed, url+"/receipt.sig": self.case.signature,
                      self.mapping_url: f.outputs}
        def local_only(uri, destination, limit):
            data = self.files[uri].read_bytes()
            self.assertTrue(0 < len(data) <= limit)
            destination.write_bytes(data)
        get = patch.object(public, "read_public_file", side_effect=local_only)
        self.get = get.start()
        self.addCleanup(get.stop)

    def verify(self, **kwargs):
        args = dict(repo=self.f.repo, revision=self.revision, approved_key=self.case.public.read_text(),
                    platform=self.f.platform)
        return lint.verify_lint(**{**args, **kwargs})

    def test_exact_signed_receipt_and_published_input_mapping(self):
        with patch.object(public, "fetch_missing_archives", side_effect=AssertionError("Build owns archives")):
            result = self.verify()
        self.assertEqual(result["modules"], 2)
        self.assertEqual(result["lint_log_sha256"], self.payload["gate_logs"]["lint"])
        self.assertEqual(self.get.call_count, 3)
        self.assertEqual(self.get.call_args.args[0], self.mapping_url)

    def test_missing_signature_emits_no_reuse(self):
        event = self.f.root/"event.json"
        event.write_text(json.dumps({"before": self.base}))
        out = self.f.root/"output"
        self.case.signature.unlink()
        with patch.dict(os.environ, GITHUB_SHA=self.revision, GITHUB_EVENT_PATH=str(event),
                        GITHUB_EVENT_NAME="push", GITHUB_REF="refs/heads/main",
                        GITHUB_REPOSITORY=public.PUBLIC, GITHUB_OUTPUT=str(out),
                        STAGING_PUBLIC_KEY=self.case.public.read_text(),
                        STAGING_PLATFORM=json.dumps(self.f.platform)), patch.object(Path, "cwd", return_value=self.f.repo):
            with self.assertRaises(FileNotFoundError):
                lint.main()
        self.assertFalse(out.exists())

    def test_tamper_rejected_before_payload(self):
        self.case.signed.write_bytes(self.case.signed.read_bytes()+b" ")
        with self.assertRaises(subprocess.CalledProcessError):
            self.verify()
        self.assertEqual(self.get.call_count, 2)

    def test_bad_policy_mapping_and_tree(self):
        with self.assertRaises(ValueError):
            self.verify(approved_key="")
        with self.assertRaisesRegex(ValueError, "compiler/platform"):
            self.verify(platform={**self.f.platform, "machine": "arm64"})
        self.f.outputs.write_bytes(self.f.outputs.read_bytes()+b"\n")
        with self.assertRaisesRegex(ValueError, "mapping digest"):
            self.verify()
        (self.f.repo/"Qatlib.lean").write_text("changed")
        with self.assertRaisesRegex(ValueError, "tracked modifications"):
            self.verify()

    def test_even_signed_incomplete_evidence_fails(self):
        for field, name, value in (("source", "tree", "a"*40), ("producer", "repo", "someone/fork"),
                                   ("gate_status", "lint", "failed"), ("gate_logs", "lint", ""),
                                   ("gate_logs", "lint", receipt.digest(b""))):
            with self.subTest(field=field, name=name):
                bad = copy.deepcopy(self.payload)
                bad[field][name] = value
                self.case.resign(bad)
                with self.assertRaises(ValueError):
                    self.verify()

    def test_lint_alone_is_not_enough(self):
        with self.assertRaisesRegex(ValueError, "six native"):
            lint.complete_lint_gate(self.f.repo, self.base)
        text = (ROOT/BUILD).read_text()
        for line in lint.NATIVE_GATE.splitlines()[1:-1]:
            with patch.object(receipt, "git", return_value=text.replace(line+"\n", "").encode()):
                with self.assertRaisesRegex(ValueError, "six native"):
                    lint.complete_lint_gate(self.f.repo, self.revision)


if __name__ == "__main__":
    unittest.main()
