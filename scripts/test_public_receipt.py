"""Synthetic exact-source/actual-byte fixtures, never mathematical evidence."""
import copy
import hashlib
import io
from pathlib import Path
import subprocess
import unittest
from unittest.mock import Mock,patch

import public_receipt as p
import verification_receipt as v
import test_verification_receipt as fixture_module


class PublicReceiptTest(unittest.TestCase):
    def setUp(self):
        self.fixture = fixture_module.VerificationReceiptTests()
        self.fixture.setUp()
        self.addCleanup(self.fixture.doCleanups)
        f = self.fixture
        self.producer = {"repo": p.STAGE, "ref": "refs/heads/main", "commit": "a"*40,
                         "run": "123", "run_attempt": "1", "workflow_ref": p.WORKFLOW_REF}
        self.payload = v.make_receipt(f.identity, f.platform, self.producer, f.outputs, f.modules, f.audit, f.gates)
        self.evidence = f.root / "evidence"
        self.evidence.mkdir()
        self.signed = self.evidence / "unsigned-evidence.json"
        self.signature = self.evidence / "receipt.sig"
        self.key = f.root / "test-key.pem"
        self.public = f.root / "test-public.pem"
        subprocess.run(["openssl","genpkey","-algorithm","ED25519","-out",str(self.key)],check=True,capture_output=True)
        subprocess.run(["openssl","pkey","-in",str(self.key),"-pubout","-out",str(self.public)],check=True,capture_output=True)
        self.resign(self.payload)

    def resign(self, payload):
        self.signed.write_bytes(v.canonical(payload))
        v.sign(self.signed,self.key,self.signature)

    def verify(self, **kwargs):
        f = self.fixture
        params = dict(repo=f.repo,revision=f.git("rev-parse","HEAD"),mapping=f.outputs,
                      archives=f.archives,signed=self.signed,signature=self.signature,
                      approved_key=self.public,platform=f.platform)
        params.update(kwargs)
        return p.confirm_public_receipt(**params)

    def test_exact_stage_signature_source_mapping_and_archive_bytes(self):
        result = self.verify()
        self.assertEqual(result["status"],"verified_staging_reuse")
        self.assertEqual(result["modules"],2)
        self.assertNotEqual(result["public_commit"],result["producer"]["commit"])
        (self.fixture.archives/self.fixture.modules[0]["archive"]).write_bytes(b"altered")
        with self.assertRaisesRegex(ValueError,"actual archive bytes"):
            self.verify()

    def test_wrong_platform_source_and_signed_producer_rejected(self):
        with self.assertRaisesRegex(ValueError,"compiler/platform"):
            self.verify(platform={**self.fixture.platform,"machine":"arm64"})
        bad = copy.deepcopy(self.payload)
        bad["producer"]["repo"] = "example/fork"
        self.resign(bad)
        with self.assertRaisesRegex(ValueError,"producer"):
            self.verify()
        self.resign(self.payload)
        (self.fixture.repo/"Qatlib/Leaf.lean").write_text("changed")
        with self.assertRaisesRegex(ValueError,"tracked modifications"):
            self.verify()

    def test_wrong_signature_manifest_or_missing_archive_not_accepted(self):
        self.signed.write_bytes(self.signed.read_bytes()+b" ")
        with self.assertRaises(subprocess.CalledProcessError):
            self.verify()
        self.resign(self.payload)
        original = self.fixture.outputs.read_bytes()
        self.fixture.outputs.write_bytes(original+b"\n")
        with self.assertRaisesRegex(ValueError,"mapping digest"):
            self.verify()
        self.fixture.outputs.write_bytes(original)
        (self.fixture.archives/self.fixture.modules[0]["archive"]).rename(self.fixture.root/"missing-fixture")
        with self.assertRaises(FileNotFoundError):
            self.verify()

    def test_only_missing_signed_archives_are_fetched_and_hash_verified(self):
        row=self.fixture.modules[0]
        source=self.fixture.archives/row["archive"]
        original=source.read_bytes()
        source.rename(self.fixture.root/"retained")
        opener=Mock()
        opener.open.return_value=io.BytesIO(original)
        with patch.object(p.urllib.request,"build_opener",return_value=opener):
            result=self.verify(allow_download=True)
        self.assertEqual(result["downloaded_archives"],1)
        self.assertEqual(source.read_bytes(),original)
        self.assertEqual(opener.open.call_args.args[0].full_url,p.ARTIFACT_BASE+"/"+row["archive"].removesuffix(".ltar")+".art")
        source.rename(self.fixture.root/"retained-second")
        opener.open.return_value=io.BytesIO(b"wrong archive")
        with patch.object(p.urllib.request,"build_opener",return_value=opener):
            with self.assertRaisesRegex(ValueError,"signed SHA256"):
                self.verify(allow_download=True)
        self.assertFalse(source.exists())

    def test_workflow_keeps_every_gate_on_receipt_miss(self):
        workflow = (Path(__file__).resolve().parents[1]/".github/workflows/build.yml").read_text()
        def step(name):
            return workflow.split("      - name: "+name+"\n",1)[1].split("\n      - name:",1)[0]
        preflight=step("Try an independently trusted exact Staging receipt")
        self.assertIn("github.repository == 'quantum-atlas-ai/qatlib'",preflight)
        self.assertIn("steps.check_r2.outputs.hit_kind == 'exact'",preflight)
        self.assertIn("continue-on-error: true",preflight)
        self.assertIn("scripts/public_receipt.py",preflight)
        for name in ("Install elan","Fetch Mathlib, Physlib, and Qatlib caches",
                     "Materialize cached artifacts and build Qatlib incrementally",
                     "Run kernel soundness and transitive axiom audit",
                     "Exercise actual audit on disposable negative fixtures"):
            self.assertIn("if: steps.receipt.outputs.reuse != 'true'",step(name))
        signing=step("Sign actual Staging audit with the approved protected key")
        self.assertIn("github.repository == 'quantum-atlas-ai/qatlib-staging'",signing)
        self.assertIn("github.ref == 'refs/heads/main'",signing)
        self.assertIn("github.event_name == 'workflow_dispatch'",signing)

    def test_real_signature_from_protected_key_material_matches_approved_public_key(self):
        self.signature.write_bytes(b"previous fixture")
        p.sign_staging_artifact(self.evidence,self.public.read_text(),self.key.read_text(),
                                temp_root=self.fixture.root)
        self.assertEqual(self.verify()["status"],"verified_staging_reuse")
        with self.assertRaises(ValueError):
            p.sign_staging_artifact(self.evidence,"",self.key.read_text(),temp_root=self.fixture.root)


if __name__ == "__main__":
    unittest.main()
