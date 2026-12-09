"""Fail-closed cross-repository verification receipt (no automatic gate bypass).

A trusted *actual Staging main* build may produce this deterministic evidence
after Build, Lint, full Axiom Audit and negative fixtures pass. A consumer
must independently obtain a trusted public signing key and verify the
signature, exact source/dependencies/platform, complete artifact inventory,
and the published mapping. A green CI check by itself is never a receipt.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import platform
import re
import subprocess
from typing import Any

SCHEMA = "qatlib.verification-receipt.v1"
ALLOWLIST = ["Classical.choice", "Quot.sound", "propext"]
GATES = ("build_wfail", "lint", "axiom_audit", "negative_fixtures")
INPUTS = ("Qatlib", "Qatlib.lean", "lakefile.toml", "lean-toolchain", "lake-manifest.json")
DRIVERS = ("scripts/audit.lean", "scripts/lint.lean", "scripts/test_kernel_audit_runtime.py",
           "scripts/complete_outputs.py", ".github/workflows/build.yml")
HEX40 = re.compile(r"[0-9a-f]{40}")
HEX64 = re.compile(r"[0-9a-f]{64}")
HASH16 = re.compile(r"[0-9a-f]{16}")


def fail(message: str):
    raise ValueError(message)


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def file_digest(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def canonical(data: Any) -> bytes:
    return (json.dumps(data, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n").encode()


def git(repo: Path, *args: str) -> bytes:
    return subprocess.check_output(["git", "-C", str(repo), *args])


def source_identity(repo: Path, revision: str) -> dict:
    tree = git(repo, "rev-parse", f"{revision}^{{tree}}").decode().strip()
    input_ids = git(repo, "rev-parse", *(f"{revision}:{p}" for p in INPUTS))
    rows = []
    for raw in git(repo, "ls-tree", "-rz", revision, "--", "Qatlib", "Qatlib.lean").split(b"\0"):
        if not raw:
            continue
        fields, name = raw.split(b"\t", 1)
        path = name.decode("utf-8")
        if not path.endswith(".lean"):
            continue
        mode, kind, oid = fields.decode().split()
        if kind != "blob" or mode not in ("100644", "100755") or not HEX40.fullmatch(oid):
            fail(f"invalid Lean source entry: {path}")
        rows.append({"path":path,"module":".".join(PurePosixPath(path).with_suffix("").parts),"source_oid":oid})
    rows.sort(key=lambda row:row["module"])
    if len(rows)<2 or len({r["module"] for r in rows}) != len(rows) or "Qatlib" not in {r["module"] for r in rows}:
        fail("incomplete mathematical source inventory")
    return {
        "tree":tree, "input_tree":digest(input_ids), "toolchain":git(repo,"show",f"{revision}:lean-toolchain").decode().strip(),
        "lock_sha256":digest(git(repo,"show",f"{revision}:lake-manifest.json")),
        "driver_sha256":{p:digest(git(repo,"show",f"{revision}:{p}")) for p in DRIVERS},
        "axiom_allowlist":ALLOWLIST, "module_inventory_sha256":digest(canonical(rows)),
        "modules":rows,
    }


def platform_identity(lean_version: str) -> dict:
    return {"system":platform.system(),"machine":platform.machine(),
            "libc":list(platform.libc_ver()),"lean_version":lean_version.strip()}


def mapping(path: Path) -> dict[str,str]:
    lines=path.read_text(encoding="utf-8").splitlines()
    if not lines or not isinstance(json.loads(lines[0]), str):
        fail("invalid native mapping header")
    result={}
    for line in lines[1:]:
        row=json.loads(line)
        if (not isinstance(row,list) or len(row)!=2 or not isinstance(row[0],str)
            or not isinstance(row[1],str) or not HASH16.fullmatch(row[0])
            or not re.fullmatch(r"[0-9a-f]{16}\.ltar",row[1]) or row[0] in result):
            fail("invalid or duplicate native mapping entry")
        result[row[0]]=row[1]
    if not result:fail("empty native mapping")
    return result


def audit_evidence(path: Path, expected_modules: int) -> dict:
    raw=path.read_bytes(); text=raw.decode("utf-8")
    matches=re.findall(r"^AXIOM_AUDIT_OK modules=(\d+) declarations=(\d+) public=(\d+) private=(\d+)$",text,re.M)
    sorry=re.findall(r"^SORRY_FREE_OK declarations=(\d+)$",text,re.M)
    if len(matches)!=1 or len(sorry)!=1 or "AXIOM_AUDIT_ERROR" in text:
        fail("missing unique complete successful full audit")
    modules,decls,public,private=map(int,matches[0])
    if modules!=expected_modules or decls<=0 or public+private!=decls or int(sorry[0])!=decls:
        fail("audit coverage/declaration counts do not match full inventory")
    return {"modules":modules,"declarations":decls,"public":public,"private":private,"log_sha256":digest(raw)}


def module_evidence(repo: Path, identity: dict, outputs: Path, artifacts: Path) -> list[dict]:
    """Read actual build traces and content-addressed archives; no source guess."""
    native=mapping(outputs); root=repo/".lake/build/lib/lean"; rows=[]; seen=set()
    for row in identity["modules"]:
        rel=Path(row["path"]).with_suffix("")
        trace=root/(rel.as_posix()+".trace")
        try:data=json.loads(trace.read_text(encoding="utf-8"))
        except (OSError,json.JSONDecodeError) as error:raise ValueError(f"missing or invalid trace: {row['module']}") from error
        dep=data.get("depHash")
        if dep not in native or dep in seen:fail(f"missing/duplicate module mapping: {row['module']}")
        seen.add(dep);archive=native[dep]
        if not (artifacts/archive).is_file():fail(f"missing archive: {archive}")
        # Actual audited module artifacts and archive bytes, including
        # private/server companions when emitted by the pinned compiler.
        companions={}
        for suffix in (".olean",".olean.private",".olean.server",".ilean",".ir",".ir.sig"):
            p=root/(rel.as_posix()+suffix)
            if p.is_file():companions[suffix]=file_digest(p)
        required={".olean"} if row["module"]=="Qatlib" else {".olean",".olean.private",".olean.server"}
        if not required<=set(companions):fail(f"missing audited compiled companions: {row['module']}")
        rows.append({**row,"source_sha256":file_digest(repo/row["path"]),"dep_hash":dep,"archive":archive,"archive_sha256":file_digest(artifacts/archive),"compiled":companions})
    if seen!=set(native):fail("native mapping includes entries outside exact source module inventory")
    return rows


def make_receipt(identity: dict, platform_: dict, producer: dict, outputs: Path,
                 modules: list[dict], audit: dict, gate_logs: dict[str,str]) -> dict:
    if set(gate_logs)!=set(GATES) or any(not HEX64.fullmatch(x) for x in gate_logs.values()):
        fail("all actual gate log digests are required")
    if gate_logs["axiom_audit"]!=audit["log_sha256"]:fail("audit log digest mismatch")
    return {"schema":SCHEMA,"producer":producer,"source":identity,"platform":platform_,
            "outputs_sha256":file_digest(outputs),"module_evidence":modules,
            "module_evidence_sha256":digest(canonical(modules)),"audit":audit,"gate_logs":gate_logs,"gate_status":{gate:"success" for gate in GATES}}


def verify_payload(receipt: dict, expected: dict, platform_: dict, producer: dict,
                   outputs: Path, archives: Path | None = None) -> None:
    if receipt.get("schema")!=SCHEMA:fail("unsupported receipt schema")
    if receipt.get("producer")!=producer:fail("unexpected trusted producer identity")
    if receipt.get("source")!=expected:fail("source/dependency/toolchain/audit identity differs")
    if receipt.get("platform")!=platform_:fail("compiler/platform differs")
    if receipt.get("outputs_sha256")!=file_digest(outputs):fail("published mapping digest mismatch")
    native=mapping(outputs)
    rows=receipt.get("module_evidence")
    if not isinstance(rows,list) or digest(canonical(rows))!=receipt.get("module_evidence_sha256"):
        fail("module evidence digest mismatch")
    if len(rows)!=len(expected["modules"]) or len(rows)!=len(native):fail("module inventory coverage mismatch")
    seen=set()
    for row,want in zip(rows,expected["modules"]):
        if any(row.get(k)!=v for k,v in want.items()):fail("module/source identity mismatch")
        dep,archive=row.get("dep_hash"),row.get("archive")
        if dep not in native or dep in seen or archive!=native[dep]:fail("module native artifact identity mismatch")
        seen.add(dep)
        if not HEX64.fullmatch(row.get("archive_sha256","")):fail("missing archive digest")
        if not HEX64.fullmatch(row.get("source_sha256","")):fail("missing source digest")
        compiled=row.get("compiled")
        required={".olean"} if want["module"]=="Qatlib" else {".olean",".olean.private",".olean.server"}
        if (not isinstance(compiled,dict) or not required<=set(compiled)
                or any(not isinstance(v,str) or not HEX64.fullmatch(v) for v in compiled.values())):fail("missing audited compiled identity")
        if archives is not None and file_digest(archives/archive)!=row["archive_sha256"]:
            fail("actual archive bytes differ from receipt")
    if seen!=set(native):fail("native mapping has uncovered entries")
    audit=receipt.get("audit",{})
    if (audit.get("modules")!=len(rows) or not isinstance(audit.get("declarations"),int)
         or audit["declarations"]<=0 or audit.get("public",-1)+audit.get("private",-1)!=audit["declarations"]):
        fail("incomplete full audit evidence")
    if receipt.get("gate_status")!={gate:"success" for gate in GATES}:fail("missing actual gate success status")
    gate_logs=receipt.get("gate_logs",{})
    if (set(gate_logs)!=set(GATES) or any(not HEX64.fullmatch(v) for v in gate_logs.values())
            or gate_logs["axiom_audit"]!=audit.get("log_sha256")):fail("missing gate evidence")


def bind_registry(receipt_path: Path, registry: Path, manifest_path: Path) -> dict:
    """Bind declaration export to the exact audited leaf artifacts and source."""
    receipt=read_json(receipt_path)
    manifest=read_json(manifest_path)
    if (manifest.get("format")!="qatlib-metadata.declarations.v1"
        or manifest.get("namespace")!="Qatlib"
        or manifest.get("commit")!=receipt["producer"]["commit"]
        or manifest.get("toolchain")!=receipt["source"]["toolchain"]
        or manifest.get("declarations_file")!=registry.name
        or manifest.get("declarations_sha256")!=file_digest(registry)):
        fail("registry identity differs from audited source")
    evidence={row["path"]:row for row in receipt["module_evidence"] if row["module"]!="Qatlib"}
    module_rows=manifest.get("modules",[])
    actual={row["file"]:row for row in module_rows}
    if len(actual)!=len(module_rows) or set(actual)!=set(evidence):
        fail("registry leaf module inventory differs from audited source")
    count=0
    for file,row in actual.items():
        audited=evidence[file]
        if (row.get("module")!=audited["module"] or row.get("source_sha256")!=audited["source_sha256"] or row.get("dep_hash")!=audited["dep_hash"]
            or row.get("artifacts")!={k:audited["compiled"][k] for k in (".olean",".olean.server",".olean.private")}):
            fail(f"registry compiled identity differs from audited module: {file}")
        n=row.get("declaration_count")
        if type(n) is not int or n<0:fail("missing per-module declaration count")
        count+=n
    if count!=manifest.get("declaration_count"):fail("registry module counts differ")
    return {"schema":"qatlib.registry-binding.v1","producer":receipt["producer"],
            "receipt_sha256":file_digest(receipt_path),"outputs_sha256":receipt["outputs_sha256"],
            "module_evidence_sha256":receipt["module_evidence_sha256"],
            "registry_manifest_sha256":file_digest(manifest_path),"declarations_sha256":file_digest(registry),
            "module_count":len(actual),"declaration_count":count}


def sign(receipt_path: Path, key: Path, signature: Path) -> None:
    subprocess.run(["openssl","pkeyutl","-sign","-rawin","-inkey",str(key),
                    "-in",str(receipt_path),"-out",str(signature)],check=True)


def verify_signature(receipt_path: Path, signature: Path, trusted_key: Path) -> None:
    # The key must come from approved infrastructure, never the PR candidate.
    subprocess.run(["openssl","pkeyutl","-verify","-rawin","-pubin","-inkey",str(trusted_key),
                    "-in",str(receipt_path),"-sigfile",str(signature)],check=True,capture_output=True)


def verify(receipt_path: Path, signature: Path, trusted_key: Path, *, expected: dict,
           platform_: dict, producer: dict, outputs: Path, archives: Path) -> None:
    # Actual reuse must supply archives. A payload-only match is not sufficient.
    verify_signature(receipt_path,signature,trusted_key)
    verify_payload(json.loads(receipt_path.read_text()),expected,platform_,producer,outputs,archives)



def read_json(path: Path):
    return json.loads(path.read_text(encoding="utf-8"))


def exact_checkout(repo: Path, revision: str) -> None:
    if git(repo,"rev-parse","HEAD").decode().strip()!=revision:
        fail("producer checkout is not the requested exact revision")
    if git(repo,"status","--porcelain","--untracked-files=no").strip():
        fail("producer checkout has tracked modifications")


def gate_log_evidence(paths: dict[str,Path], result_path: Path) -> dict[str,str]:
    results=read_json(result_path)
    if set(results)!=set(GATES) or set(paths)!=set(GATES):
        fail("missing actual gate result or log")
    hashes={gate:file_digest(path) for gate,path in paths.items()}
    for gate,result in results.items():
        if result!={"exit_code":0,"log_sha256":hashes[gate]}:
            fail(f"actual gate did not pass or its log changed: {gate}")
    return hashes


def main() -> None:
    parser=argparse.ArgumentParser(description=__doc__)
    sub=parser.add_subparsers(dest="command",required=True)
    identity=sub.add_parser("identity")
    for p in (identity,):
        p.add_argument("--repo",type=Path,default=Path("."))
        p.add_argument("--revision",default="HEAD")
    for mode in ("capture","emit","verify"):
        p=sub.add_parser(mode)
        p.add_argument("--repo",type=Path,default=Path("."))
        p.add_argument("--revision",required=True)
        p.add_argument("--platform",type=Path,required=True)
        p.add_argument("--producer",type=Path,required=True)
        p.add_argument("--outputs",type=Path,required=True)
        p.add_argument("--archives",type=Path,required=True)
        p.add_argument("--receipt",type=Path,required=True)
        if mode!="capture":p.add_argument("--signature",type=Path,required=True)
        if mode in ("capture","emit"):
            p.add_argument("--gate-results",type=Path,required=True)
            for gate in GATES:p.add_argument("--"+gate.replace("_","-")+"-log",type=Path,required=True)
            if mode=="emit":p.add_argument("--signing-key",type=Path,required=True)
        else:
            p.add_argument("--trusted-key",type=Path,required=True)
    bind=sub.add_parser("bind-registry")
    for name in ("receipt","registry","manifest","out"):
        bind.add_argument("--"+name,type=Path,required=True)
    args=parser.parse_args()
    if args.command=="bind-registry":
        args.out.write_bytes(canonical(bind_registry(args.receipt,args.registry,args.manifest)))
        print("REGISTRY_BINDING_OK",digest(args.out.read_bytes()))
        return
    source=source_identity(args.repo,args.revision)
    if args.command=="identity":
        print(canonical(source).decode(),end="")
        return
    platform_=read_json(args.platform);producer=read_json(args.producer)
    if args.command in ("capture","emit"):
        exact_checkout(args.repo,args.revision)
        paths={gate:getattr(args,gate+"_log") for gate in GATES}
        logs=gate_log_evidence(paths,args.gate_results)
        audit=audit_evidence(paths["axiom_audit"],len(source["modules"]))
        rows=module_evidence(args.repo,source,args.outputs,args.archives)
        receipt=make_receipt(source,platform_,producer,args.outputs,rows,audit,logs)
        verify_payload(receipt,source,platform_,producer,args.outputs,args.archives)
        args.receipt.write_bytes(canonical(receipt))
        if args.command=="emit":
            sign(args.receipt,args.signing_key,args.signature)
            print("SIGNED_VERIFICATION_RECEIPT_OK",digest(args.receipt.read_bytes()))
        else:
            print("UNSIGNED_VERIFICATION_EVIDENCE_ONLY",digest(args.receipt.read_bytes()))
    else:
        verify(args.receipt,args.signature,args.trusted_key,expected=source,platform_=platform_,
               producer=producer,outputs=args.outputs,archives=args.archives)
        print("SIGNED_VERIFICATION_RECEIPT_VERIFIED",digest(args.receipt.read_bytes()))


if __name__=="__main__":
    main()
