"""Admit only an explicitly pinned successful Staging main registry artifact.
This is a cache of declarations, not permission to skip mathematical gates.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import urllib.request

import verification_receipt as receipts

REPO = "quantum-atlas-ai/qatlib-staging"
WORKFLOW = ".github/workflows/build.yml"
SHA40 = re.compile(r"[a-f0-9]{40}")
SHA64 = re.compile(r"[a-f0-9]{64}")
RUN_ID = re.compile(r"[1-9][0-9]{0,19}")


def input_identity(run_id: str, commit: str, manifest: str) -> None:
    if not (RUN_ID.fullmatch(run_id) and SHA40.fullmatch(commit) and SHA64.fullmatch(manifest)):
        raise ValueError("previous registry requires exact run ID, Git commit and manifest SHA256")


def get_json(path: str) -> dict:
    req = urllib.request.Request(
        "https://api.github.com/repos/" + REPO + "/" + path,
        headers={"User-Agent": "qatlib-staging-registry", "Accept": "application/vnd.github+json",
                 "Authorization": "Bearer " + os.environ["GH_TOKEN"]},
    )
    with urllib.request.urlopen(req, timeout=30) as reply:
        return json.load(reply)


def check_run(run: dict, run_id: str, commit: str) -> dict:
    if (str(run.get("id")) != run_id or run.get("head_sha") != commit
            or run.get("head_branch") != "main" or run.get("event") != "workflow_dispatch"
            or run.get("status") != "completed" or run.get("conclusion") != "success"
            or run.get("path") != WORKFLOW or (run.get("head_repository") or {}).get("full_name") != REPO
            or (run.get("repository") or {}).get("full_name") != REPO
            or type(run.get("run_attempt")) is not int or run["run_attempt"] < 1):
        raise ValueError("previous registry producer is not a successful canonical Staging main workflow")
    return {"repo": REPO, "ref": "refs/heads/main", "commit": commit,
            "run": run_id, "run_attempt": str(run["run_attempt"]),
            "workflow_ref": REPO + "/" + WORKFLOW + "@refs/heads/main"}


def check_artifact(response: dict, run_id: str, commit: str) -> dict:
    name = "qatlib-verified-registry-" + commit
    candidates = [r for r in response.get("artifacts", []) if r.get("name") == name]
    if len(candidates) != 1:
        raise ValueError("expected one exact previous registry artifact")
    row = candidates[0]
    scope = row.get("workflow_run") or {}
    if (row.get("expired") is not False or str(scope.get("id")) != run_id
            or scope.get("head_sha") != commit or scope.get("head_branch") != "main"
            or type(row.get("id")) is not int or row["id"] <= 0
            or not re.fullmatch(r"sha256:[a-f0-9]{64}", (row.get("digest") or ""))):
        raise ValueError("previous registry artifact is expired or has mismatched producer")
    return row


def admit(run_id: str, commit: str, manifest_digest: str) -> dict:
    input_identity(run_id, commit, manifest_digest)
    run = get_json("actions/runs/" + run_id)
    producer = check_run(run, run_id, commit)
    artifact = check_artifact(get_json("actions/runs/" + run_id + "/artifacts?per_page=100"), run_id, commit)
    return {"producer": producer, "artifact_id": artifact["id"], "artifact_name": artifact["name"],
            "artifact_digest": artifact["digest"], "manifest_sha256": manifest_digest}


def validate_snapshot(repo: Path, previous: Path, expected: dict, artifact: Path) -> dict:
    producer = expected["producer"]
    commit = producer["commit"]
    current = receipts.git(repo, "rev-parse", "HEAD").decode().strip()
    if receipts.git(previous, "rev-parse", "HEAD").decode().strip() != commit:
        raise ValueError("previous source is not the exact historical commit")
    if subprocess.run(["git", "-C", str(repo), "merge-base", "--is-ancestor", commit, current],
                      check=False).returncode:
        raise ValueError("previous registry is not from an ancestor of the current Staging revision")
    for filename in ("declarations.jsonl", "declarations.manifest.json", "unsigned-evidence.json",
                     "registry-binding.json", "full-outputs.jsonl", "producer.json", "platform.json"):
        p = artifact / filename
        if not p.is_file() or p.is_symlink():
            raise ValueError("missing previous registry file " + filename)
    manifest = artifact / "declarations.manifest.json"
    if receipts.file_digest(manifest) != expected["manifest_sha256"]:
        raise ValueError("previous registry manifest differs from independently supplied digest")
    if receipts.read_json(artifact / "producer.json") != producer:
        raise ValueError("prior evidence producer differs from trusted GitHub run")
    receipt = receipts.read_json(artifact / "unsigned-evidence.json")
    receipts.verify_payload(receipt, receipts.source_identity(previous, commit),
                            receipts.read_json(artifact / "platform.json"), producer,
                            artifact / "full-outputs.jsonl")
    binding = receipts.bind_registry(artifact / "unsigned-evidence.json", artifact / "declarations.jsonl", manifest)
    if binding != receipts.read_json(artifact / "registry-binding.json"):
        raise ValueError("previous registry binding differs from verified payload")
    return binding


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest="command", required=True)
    admission = sub.add_parser("admit")
    for field in ("run-id", "commit", "manifest-sha256"):
        admission.add_argument("--" + field, required=True)
    admission.add_argument("--out", required=True, type=Path)
    check = sub.add_parser("validate")
    for field in ("repo", "previous", "admission", "artifact"):
        check.add_argument("--" + field, required=True, type=Path)
    a = p.parse_args()
    if a.command == "admit":
        value = admit(a.run_id, a.commit, a.manifest_sha256)
        a.out.write_bytes(receipts.canonical(value))
        print("PREVIOUS_REGISTRY_PRODUCER_OK", value["producer"]["run"], value["artifact_id"])
    else:
        value = validate_snapshot(a.repo, a.previous, receipts.read_json(a.admission), a.artifact)
        print("PREVIOUS_REGISTRY_BINDING_OK", value["registry_manifest_sha256"], value["module_count"])


if __name__ == "__main__":
    main()
