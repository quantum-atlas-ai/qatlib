"""Publish the signed Staging receipt only after the same tree is public.

No signing key is read during publication. A guarded main-only workflow
supplies the R2 write credential and the approved public verification key.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import tempfile
import subprocess
import urllib.request

import previous_registry as previous
import public_receipt as public
import verification_receipt as receipt

R2_PRIVATE = "https://423d114d4989f5bc042102b9554f3eef.r2.cloudflarestorage.com/qatlib-cache/verification/" + public.PUBLIC


def public_api(path: str) -> dict:
    req = urllib.request.Request("https://api.github.com/repos/" + public.PUBLIC + "/" + path,
        headers={"User-Agent": "qatlib-verification-publication","Accept":"application/vnd.github+json",
                 "Authorization":"Bearer "+os.environ["GH_TOKEN"]})
    with urllib.request.urlopen(req,timeout=30) as response:
        return json.load(response)


def confirm_exposure(revision: str, pr_number: str = "", public_ref: str = "") -> str:
    if not receipt.HEX40.fullmatch(revision):
        raise ValueError("exact Public revision required")
    if pr_number and public_ref:
        raise ValueError("choose a Public PR or branch, not both")
    if pr_number:
        if not public.RUN_ID.fullmatch(pr_number):
            raise ValueError("invalid Public PR number")
        pr = public_api("pulls/" + pr_number)
        head,base=pr["head"],pr["base"]
        if (str(pr["number"])!=pr_number or pr["state"]!="open" or
                head["sha"]!=revision or head["repo"]["full_name"]!=public.PUBLIC or
                base["repo"]["full_name"]!=public.PUBLIC or base["ref"]!="main"):
            raise ValueError("exact same-repository open Public release PR required")
    else:
        if public_ref and (not re.fullmatch(r"next/[A-Za-z0-9._/-]+",public_ref) or ".." in public_ref):
            raise ValueError("invalid canonical Public release branch")
        ref=public_api("git/ref/heads/"+(public_ref or "main"))
        if ref["object"]["sha"]!=revision:
            raise ValueError("requested revision is not the actual canonical Public branch")
    commit=public_api("git/commits/"+revision)
    tree=commit["tree"]["sha"]
    if commit["sha"]!=revision or not receipt.HEX40.fullmatch(tree):
        raise ValueError("invalid canonical Public commit tree")
    return tree


def admit(run_id: str, staging_revision: str, public_revision: str, pr_number: str, public_ref: str = "") -> dict:
    if not public.RUN_ID.fullmatch(run_id) or not receipt.HEX40.fullmatch(staging_revision):
        raise ValueError("exact successful Staging run and revision required")
    run=previous.get_json("actions/runs/"+run_id)
    producer=previous.check_run(run,run_id,staging_revision)
    artifact=previous.check_artifact(previous.get_json("actions/runs/"+run_id+"/artifacts?per_page=100"),
                                      run_id,staging_revision)
    return {"producer":producer,"artifact_id":artifact["id"],"artifact_name":artifact["name"],
             "public_revision":public_revision,"public_pr":pr_number,"public_ref":public_ref,
            "public_tree":confirm_exposure(public_revision,pr_number,public_ref)}


def verify_publication(repo: Path, evidence: Path, admitted: dict, key: Path, platform: dict) -> tuple[Path,Path]:
    signed=evidence/"unsigned-evidence.json"
    signature=evidence/"receipt.sig"
    receipt.verify_signature(signed,signature,key)
    payload=receipt.read_json(signed)
    producer=public.stage_producer(payload)
    if producer!=admitted["producer"]:
        raise ValueError("actual signed producer differs from admitted Staging run")
    source=receipt.source_identity(repo,producer["commit"])
    if source["tree"]!=admitted["public_tree"]:
        raise ValueError("Staging tree was not exposed in the exact Public revision")
    receipt.verify_payload(payload,source,platform,producer,evidence/"full-outputs.jsonl")
    # Confirm the actual complete registry binding is still intact. It is not
    # uploaded by this workflow; the public receipt contains hashes only.
    bound=receipt.bind_registry(signed,evidence/"declarations.jsonl",evidence/"declarations.manifest.json")
    if bound!=receipt.read_json(evidence/"registry-binding.json"):
        raise ValueError("Staging registry binding changed")
    return signed,signature


def publish_file(local: Path, tree: str, name: str, temp: Path) -> None:
    if not receipt.HEX40.fullmatch(tree) or name not in ("receipt.json","receipt.sig"):
        raise ValueError("unapproved receipt destination")
    key=os.environ["LAKE_CACHE_KEY"].strip()
    if not re.fullmatch(r"[A-Za-z0-9_-]+:[A-Za-z0-9_+/=-]+",key):
        raise ValueError("R2 write credential unavailable")
    url=R2_PRIVATE+"/"+tree+"/"+name
    read=temp/(name+".readback")
    with tempfile.TemporaryDirectory(dir=temp,prefix="r2-auth-") as directory:
        config=Path(directory)/"curl.conf"
        fd=os.open(config,os.O_WRONLY|os.O_CREAT|os.O_EXCL,0o600)
        with os.fdopen(fd,"w") as stream:
            stream.write('user = "'+key+'"\n')
        auth=["curl","--silent","--show-error","--connect-timeout","10","--max-time","90",
              "--aws-sigv4","aws:amz:auto:s3","--config",str(config)]
        result=subprocess.run([*auth,"--output",str(read),"--write-out","%{http_code}",url],
                              capture_output=True,text=True,check=True)
        if result.stdout=="200":
            if read.read_bytes()!=local.read_bytes():
                raise ValueError("immutable receipt object already has different bytes")
        elif result.stdout=="404":
            subprocess.run([*auth,"--fail","--upload-file",str(local),
                            "--header","If-None-Match: *",url],check=True,capture_output=True)
        else:
            raise ValueError("cannot establish receipt object state")
        subprocess.run([*auth,"--fail","--output",str(read),url],check=True,capture_output=True)
        if read.read_bytes()!=local.read_bytes():
            raise ValueError("R2 verification receipt readback differs")
    print("PUBLIC_VERIFICATION_OBJECT_READBACK_OK",name,receipt.file_digest(read))


def main() -> None:
    parser=argparse.ArgumentParser(description=__doc__)
    subs=parser.add_subparsers(dest="command",required=True)
    admission=subs.add_parser("admit")
    for name in ("run-id","staging-revision","public-revision"):
        admission.add_argument("--"+name,required=True)
    admission.add_argument("--public-pr",default="")
    admission.add_argument("--public-ref",default="")
    admission.add_argument("--out",type=Path,required=True)
    publish=subs.add_parser("publish")
    for name in ("repo","admission","evidence","key","platform","temp"):
        publish.add_argument("--"+name,type=Path,required=True)
    a=parser.parse_args()
    if a.command=="admit":
        value=admit(a.run_id,a.staging_revision,a.public_revision,a.public_pr,a.public_ref)
        a.out.write_bytes(receipt.canonical(value))
        print("PUBLIC_EXACT_TREE_ADMITTED",value["public_tree"],value["producer"]["run"])
    else:
        value=receipt.read_json(a.admission)
        if confirm_exposure(value["public_revision"],value["public_pr"],value["public_ref"])!=value["public_tree"]:
            raise ValueError("Public exposure changed")
        signed,signature=verify_publication(a.repo,a.evidence,value,a.key,receipt.read_json(a.platform))
        publish_file(signed,value["public_tree"],"receipt.json",a.temp)
        publish_file(signature,value["public_tree"],"receipt.sig",a.temp)


if __name__=="__main__":
    try:
        main()
    except (ValueError,OSError,KeyError,TypeError,subprocess.SubprocessError) as error:
        # Never echo subprocess command lines: the guarded R2 credential is
        # passed to curl and must not enter the public log.
        raise SystemExit("VERIFICATION_RECEIPT_PUBLICATION_FAILED "+type(error).__name__) from None
