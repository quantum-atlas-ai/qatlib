"""Synthetic exact-source/actual-byte fixtures, never mathematical evidence."""
import copy
import hashlib
import io
from pathlib import Path
import subprocess
import tempfile
import textwrap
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

    def test_reuses_tls_but_still_checks_every_archive(self):
        class Response(io.BytesIO):
            status = 200

        payload = {"module_evidence": [
            {"archive": f"{n:016x}.ltar", "archive_sha256": hashlib.sha256(raw).hexdigest()}
            for n, raw in enumerate([b"one",b"two",b"three"])]}
        folder = self.fixture.root/"cold"
        with patch.object(p,"use_direct_connections",return_value=True), \
             patch.object(p.http.client,"HTTPSConnection") as factory:
            connection = factory.return_value
            connection.getresponse.side_effect = [Response(b"one"),Response(b"two"),Response(b"corrupt")]
            with self.assertRaisesRegex(ValueError,"signed SHA256"):
                p.fetch_missing_archives(payload,folder,workers=1)
            factory.assert_called_once()
            self.assertEqual(connection.request.call_count,3)
            self.assertEqual(len(list(folder.iterdir())),2)
            self.assertFalse((folder/"0000000000000002.ltar").exists())
            connection.close.assert_called()

    def test_uses_standard_opener_for_configured_proxy(self):
        with patch.object(p.urllib.request,"getproxies",return_value={"https":"http://proxy.invalid"}), \
             patch.object(p.urllib.request,"proxy_bypass",return_value=False):
            self.assertFalse(p.use_direct_connections())

    def test_persistent_connection_rejects_redirects_and_closes_on_error(self):
        class Redirect(io.BytesIO):
            status, reason, headers = 302, "Found", {"Location":"https://other.invalid"}

        with patch.object(p.http.client, "HTTPSConnection") as factory, p.ArchiveConnections() as connections:
            connection = factory.return_value
            connection.getresponse.return_value = Redirect(b"")
            with self.assertRaises(p.urllib.error.HTTPError) as raised:
                with connections.open(p.urllib.request.Request(p.ARTIFACT_BASE+"/abc.art"),timeout=30):
                    self.fail("followed an archive redirect")
            self.assertEqual(raised.exception.code,302)
            connection.close.assert_called()
            connection.request.assert_called_once()
            with self.assertRaisesRegex(ValueError,"origin"):
                with connections.open(p.urllib.request.Request("https://other.invalid"),timeout=30):
                    self.fail("unexpected origin")
            connection.request.assert_called_once()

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

    def test_release_guard_stops_before_any_compile_on_a_miss(self):
        workflow=(Path(__file__).resolve().parents[1]/".github/workflows/build.yml").read_text()
        marker="      - name: Require exact signed reuse for Public releases"
        guard=workflow.split(marker,1)[1].split("      - name:",1)[0]
        self.assertNotIn("continue-on-error",guard)
        self.assertNotIn("if:",guard)
        self.assertIn("steps.receipt.outcome",guard)
        self.assertLess(workflow.index(marker),workflow.index("      - name: Install elan"))
        script=textwrap.dedent(guard.split("run: |",1)[1])
        standard=dict(GITHUB_REPOSITORY=p.PUBLIC,GITHUB_REF="refs/pull/123/merge",
                      GITHUB_EVENT_NAME="pull_request",GITHUB_HEAD_REF="next/math",
                      PR_REPO=p.PUBLIC,GITHUB_BASE_REF="main",MAPPING_HIT="exact",
                      RECEIPT_OUTCOME="success",REUSE="true")
        with tempfile.TemporaryDirectory() as tmp:
            def check(ok,verified=False,**overrides):
                proc=subprocess.run(["bash","-ec",script],env={**standard,**overrides},cwd=tmp,
                                    text=True,capture_output=True,timeout=10)
                self.assertEqual(proc.returncode==0,ok,(overrides,proc.stderr))
                self.assertEqual("RELEASE_VERIFIED_WITHOUT_COMPILATION" in proc.stdout,verified)
            check(False)
            data=Path(tmp)/".lake/outputs.jsonl"
            data.parent.mkdir()
            data.write_text("verified manifest")
            for route in ({},{"GITHUB_HEAD_REF":"release/one"},
                          {"GITHUB_EVENT_NAME":"push","GITHUB_REF":"refs/heads/main",
                           "PR_REPO":"","GITHUB_HEAD_REF":"","GITHUB_BASE_REF":""}):
                check(True,True,**route)
                for miss in (dict(MAPPING_HIT="none"),dict(MAPPING_HIT="ancestor"),
                             dict(REUSE="false"),dict(REUSE=""),dict(RECEIPT_OUTCOME="failure"),
                             dict(RECEIPT_OUTCOME="skipped"),dict(RECEIPT_OUTCOME="cancelled")):
                    check(False,**route,**miss)
            for ordinary in (dict(GITHUB_HEAD_REF="work/proof"),dict(PR_REPO="fork/test"),
                             dict(GITHUB_REPOSITORY=p.STAGE),dict(GITHUB_EVENT_NAME="workflow_dispatch")):
                check(True,REUSE="false",**ordinary)

    def test_signed_lint_captures_all_native_checks_and_propagates_failure(self):
        workflow=(Path(__file__).resolve().parents[1]/".github/workflows/build.yml").read_text()
        capture=workflow.split("      - name: Capture actual Staging gate",1)[1].split("      - name:",1)[0]
        self.assertIn("set -euo pipefail",capture)
        body=capture.split('mkdir -p "$evidence"',1)[1].split("          python3 - ",1)[0]
        for name in ("lake lint","lake build get_cache","test_get_cache.py","test_cache_entry.py",
                     "test_lint_imports.py","test_build_contracts.py"):
            self.assertIn(name,body)
        with tempfile.TemporaryDirectory() as tmp:
            prefix="""set -euo pipefail
logs=.
n=0
probe() { n=$((n+1)); echo "$n"; test "$n" != "$STOP"; }
lake() { probe; }
python3() { probe; }
"""
            for fail in range(7):
                proc=subprocess.run(["bash","-ec",prefix+body],env={"STOP":str(fail)},cwd=tmp,
                                    text=True,capture_output=True,timeout=10)
                self.assertEqual(proc.returncode==0,fail==0,proc.stderr)
                self.assertEqual(proc.stdout.strip().splitlines()[-1],str(fail or 6))

    def test_transport_retries_are_bounded_and_integrity_errors_stop_immediately(self):
        with patch.object(p.time,"sleep") as delay:
            get=Mock(side_effect=[ConnectionResetError(),TimeoutError(),"ok"])
            self.assertEqual(p.retry_transport(get),"ok")
            self.assertEqual(delay.call_count,2)
            get=Mock(side_effect=ConnectionResetError())
            with self.assertRaises(ConnectionResetError):
                p.retry_transport(get)
            self.assertEqual(get.call_count,3)
            for exc in (ValueError("digest"),p.urllib.error.HTTPError("file",404,"missing",{},None)):
                get=Mock(side_effect=exc)
                with self.assertRaises(type(exc)):
                    p.retry_transport(get)
                self.assertEqual(get.call_count,1)

    def test_real_signature_from_protected_key_material_matches_approved_public_key(self):
        self.signature.write_bytes(b"previous fixture")
        p.sign_staging_artifact(self.evidence,self.public.read_text(),self.key.read_text(),
                                temp_root=self.fixture.root)
        self.assertEqual(self.verify()["status"],"verified_staging_reuse")
        with self.assertRaises(ValueError):
            p.sign_staging_artifact(self.evidence,"",self.key.read_text(),temp_root=self.fixture.root)


if __name__ == "__main__":
    unittest.main()
