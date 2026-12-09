"""Synthetic fixtures for fail-closed validation, never actual math evidence."""
import copy
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

import verification_receipt as v


class VerificationReceiptTests(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root=Path(self.tmp.name);self.repo=self.root/"repo";self.repo.mkdir()
        def git(*args):return subprocess.check_output(["git","-C",str(self.repo),*args],text=True).strip()
        self.git=git;git("init","-q");git("config","user.name","Fixture");git("config","user.email","fixture@example.org")
        for path in ("Qatlib.lean","Qatlib/Leaf.lean","lakefile.toml","lean-toolchain","lake-manifest.json",*v.DRIVERS):
            p=self.repo/path;p.parent.mkdir(parents=True,exist_ok=True);p.write_text("fixture "+path)
        git("add",".");git("commit","-qm","fixture")
        self.identity=v.source_identity(self.repo,"HEAD")
        self.platform={"system":"Linux","machine":"x86_64","libc":["glibc","2.39"],"lean_version":"fixture"}
        self.producer={"repo":"trusted-stage","ref":"refs/heads/main","commit":git("rev-parse","HEAD"),"run":"1"}
        self.archives=self.root/"archives";self.archives.mkdir()
        self.outputs=self.root/"outputs.jsonl";lines=['"fixture"']
        for i,row in enumerate(self.identity["modules"],1):
            dep=f"{i:016x}";archive=f"{i+3:016x}.ltar";lines.append(json.dumps([dep,archive]))
            (self.archives/archive).write_bytes(f"archive{i}".encode())
            target=self.repo/".lake/build/lib/lean"/Path(row["path"]).with_suffix("")
            target.parent.mkdir(parents=True,exist_ok=True)
            Path(str(target)+".trace").write_text(json.dumps({"depHash":dep}))
            for suffix in (".olean",".olean.private",".olean.server"):
                Path(str(target)+suffix).write_bytes((suffix+str(i)).encode())
        self.outputs.write_text("\n".join(lines)+"\n")
        self.audit_log=self.root/"audit.log";self.audit_log.write_text("SORRY_FREE_OK declarations=4\nAXIOM_AUDIT_OK modules=2 declarations=4 public=3 private=1\n")
        self.modules=v.module_evidence(self.repo,self.identity,self.outputs,self.archives)
        self.audit=v.audit_evidence(self.audit_log,2)
        self.gates={gate:v.digest(gate.encode()) for gate in v.GATES};self.gates["axiom_audit"]=self.audit["log_sha256"]
        self.receipt=v.make_receipt(self.identity,self.platform,self.producer,self.outputs,self.modules,self.audit,self.gates)

    def payload(self,data=None,**kwargs):
        args={"expected":self.identity,"platform_":self.platform,"producer":self.producer,"outputs":self.outputs,"archives":self.archives}
        args.update(kwargs);v.verify_payload(self.receipt if data is None else data,**args)

    def test_exact_payload_and_tampered_archive(self):
        self.payload()
        p=self.archives/self.modules[0]["archive"];p.write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError,"actual archive bytes"):
            self.payload()

    def test_mismatch_identity_platform_and_producer(self):
        for key,value in [("expected",{**self.identity,"input_tree":"0"*64}),("platform_",{**self.platform,"machine":"arm64"}),("producer",{**self.producer,"run":"2"})]:
            with self.subTest(key=key),self.assertRaises(ValueError):self.payload(**{key:value})

    def test_missing_module_recomputed_hash_does_not_pass(self):
        bad=copy.deepcopy(self.receipt);bad["module_evidence"].pop()
        bad["module_evidence_sha256"]=v.digest(v.canonical(bad["module_evidence"]))
        with self.assertRaisesRegex(ValueError,"inventory coverage"):self.payload(bad)

    def test_missing_companion_and_changed_audit(self):
        bad=copy.deepcopy(self.receipt)
        leaf=next(r for r in bad["module_evidence"] if r["module"]!="Qatlib")
        leaf["compiled"].pop(".olean.private")
        bad["module_evidence_sha256"]=v.digest(v.canonical(bad["module_evidence"]))
        with self.assertRaisesRegex(ValueError,"compiled identity"):self.payload(bad)
        bad=copy.deepcopy(self.receipt);bad["audit"]["modules"]=0
        with self.assertRaisesRegex(ValueError,"incomplete full audit"):self.payload(bad)
        self.audit_log.write_text("AXIOM_AUDIT_OK modules=2 declarations=4 public=3 private=1\n")
        with self.assertRaisesRegex(ValueError,"missing unique"):v.audit_evidence(self.audit_log,2)

    def test_gate_status_and_log_digests_are_required(self):
        bad=copy.deepcopy(self.receipt);bad["gate_status"]["lint"]="skipped"
        with self.assertRaisesRegex(ValueError,"gate success"):self.payload(bad)
        paths={gate:self.root/(gate+".log") for gate in v.GATES}
        for gate,p in paths.items():p.write_text(gate)
        result=self.root/"results.json"
        results={gate:{"exit_code":0,"log_sha256":v.file_digest(p)} for gate,p in paths.items()}
        result.write_text(json.dumps(results));self.assertEqual(len(v.gate_log_evidence(paths,result)),4)
        results["lint"]["exit_code"]=1;result.write_text(json.dumps(results))
        with self.assertRaisesRegex(ValueError,"lint"):v.gate_log_evidence(paths,result)

    def test_registry_binding_rejects_partial_or_changed_compiled_export(self):
        receipt=self.root/"receipt.json";receipt.write_bytes(v.canonical(self.receipt))
        registry=self.root/"declarations.jsonl";registry.write_text("fixture row\n")
        sidecar=self.root/"declarations.manifest.json"
        leaf=next(r for r in self.modules if r["module"]!="Qatlib")
        row={"file":leaf["path"],"module":leaf["module"],"dep_hash":leaf["dep_hash"],"source_sha256":leaf["source_sha256"],
             "artifacts":leaf["compiled"],"declaration_count":1}
        manifest={"format":"qatlib-metadata.declarations.v1","namespace":"Qatlib",
                  "commit":self.producer["commit"],"toolchain":self.identity["toolchain"],
                  "declarations_file":registry.name,"declarations_sha256":v.file_digest(registry),
                  "modules":[row],"declaration_count":1}
        sidecar.write_bytes(v.canonical(manifest))
        self.assertEqual(v.bind_registry(receipt,registry,sidecar)["module_count"],1)
        row["dep_hash"]="0"*16;sidecar.write_bytes(v.canonical(manifest))
        with self.assertRaisesRegex(ValueError,"compiled identity"):v.bind_registry(receipt,registry,sidecar)
        manifest["modules"]=[];sidecar.write_bytes(v.canonical(manifest))
        with self.assertRaisesRegex(ValueError,"inventory"):v.bind_registry(receipt,registry,sidecar)

    def test_signed_receipt_rejects_tampering(self):
        private=self.root/"private.pem";public=self.root/"public.pem";receipt=self.root/"receipt.json";sig=self.root/"receipt.sig"
        subprocess.run(["openssl","genpkey","-algorithm","ED25519","-out",str(private)],check=True,capture_output=True)
        subprocess.run(["openssl","pkey","-in",str(private),"-pubout","-out",str(public)],check=True,capture_output=True)
        receipt.write_bytes(v.canonical(self.receipt));v.sign(receipt,private,sig)
        v.verify(receipt,sig,public,expected=self.identity,platform_=self.platform,producer=self.producer,outputs=self.outputs,archives=self.archives)
        receipt.write_bytes(receipt.read_bytes()+b" ")
        with self.assertRaises(subprocess.CalledProcessError):
            v.verify(receipt,sig,public,expected=self.identity,platform_=self.platform,producer=self.producer,outputs=self.outputs,archives=self.archives)


if __name__=="__main__":unittest.main()
