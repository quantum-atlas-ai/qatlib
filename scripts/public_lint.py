"""Reuse only the signed lint gate. The separate Build still checks all archive bytes."""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import tempfile

import public_receipt as public
import verification_receipt as receipt


# The producer is the protected main Build workflow on the exact same tree.
# A legacy receipt for lake lint alone does not cover the other native tests.
NATIVE_GATE = """          {
            lake lint &&
            lake build get_cache &&
            python3 scripts/test_get_cache.py &&
            python3 -B scripts/test_cache_entry.py &&
            python3 scripts/test_lint_imports.py &&
            python3 scripts/test_build_contracts.py
          } 2>&1 | tee "$logs/lint.log"
"""
CAPTURE = "      - name: Capture actual Staging gate and compiled artifact evidence\n"
MAPPING_BASE = "https://lake-cache.quantum-atlas.ai/revisions/" + public.PUBLIC + "/tc/"


def release_base(repo: str, event: str, ref: str, data: dict) -> str | None:
    if repo != public.PUBLIC:
        return None
    if event == "push" and ref == "refs/heads/main":
        return data["before"]
    if event == "pull_request":
        pr = data["pull_request"]
        head, base = pr["head"], pr["base"]
        if (head.get("repo") and head["repo"]["full_name"] == repo
                and base["repo"]["full_name"] == repo and base["ref"] == "main"
                and re.fullmatch(r"(?:next|release)/.+", head["ref"])):
            return base["sha"]
    return None


def math_change(repo: Path, base: str, revision: str) -> bool:
    if not all(receipt.HEX40.fullmatch(s) and s != "0"*40 for s in (base, revision)):
        raise ValueError("exact release comparison required")
    # Both PR merge commits and main pushes are compared with the actual prior
    # base. --no-renames makes removals visible even when a file becomes a page.
    changed = receipt.git(repo, "diff", "--name-only", "--no-renames", "-z", base, revision)
    return any(p in {b"Qatlib.lean", b"lakefile.toml", b"lakefile.lean",
                     b"lean-toolchain", b"lake-manifest.json"} or
               (p.startswith(b"Qatlib/") and p.endswith(b".lean"))
               for p in changed.split(b"\0"))


def complete_lint_gate(repo: Path, revision: str) -> None:
    workflow = receipt.git(repo, "show", revision + ":.github/workflows/build.yml").decode()
    if workflow.count(CAPTURE) == 1:
        step = workflow.split(CAPTURE, 1)[1].split("\n      - ", 1)[0]
        if (step.count(NATIVE_GATE) == 1 and
                "          set -euo pipefail\n" in step.split(NATIVE_GATE, 1)[0] and
                "continue-on-error" not in step):
            return
    raise ValueError("signed Build must cover all six native lint checks")


def verify_lint(repo: Path, revision: str, approved_key: str, platform: dict) -> dict:
    if not approved_key.strip() or not isinstance(platform, dict) or set(platform) != {
            "system", "machine", "libc", "lean_version"}:
        raise ValueError("missing trusted public key or platform policy")
    receipt.exact_checkout(repo, revision)
    source = receipt.source_identity(repo, revision)
    tree, toolchain = source["tree"], source["toolchain"]
    if not receipt.HEX40.fullmatch(tree) or not re.fullmatch(
            r"leanprover/lean4:v[0-9]+\.[0-9]+\.[0-9]+(?:-[0-9A-Za-z.-]+)?", toolchain):
        raise ValueError("invalid source or toolchain identity")
    tc = toolchain.replace("/", "--").replace(":", "---")
    with tempfile.TemporaryDirectory(prefix="verified-lint-") as folder:
        root = Path(folder)
        key, signed, signature, mapping = (root/name for name in
                                          ("key.pem", "receipt.json", "receipt.sig", "inputs.jsonl"))
        key.write_text(approved_key.strip() + "\n")
        uri = public.RECEIPT_BASE + "/" + tree
        public.retry_transport(public.read_public_file, uri + "/receipt.json", signed, public.MAX_RECEIPT_BYTES)
        public.retry_transport(public.read_public_file, uri + "/receipt.sig", signature, 128)
        receipt.verify_signature(signed, signature, key)
        payload = receipt.read_json(signed)
        producer = public.stage_producer(payload)
        public.retry_transport(public.read_public_file, MAPPING_BASE + tc + "/inputs/" + source["input_tree"] + ".jsonl",
                                mapping, public.MAX_RECEIPT_BYTES)
        receipt.verify_payload(payload, source, platform, producer, mapping)
        if payload["gate_logs"]["lint"] == receipt.digest(b""):
            raise ValueError("missing lint diagnostics")
        complete_lint_gate(repo, revision)
        return {"revision": revision, "tree": tree, "producer": producer,
                "receipt_sha256": receipt.file_digest(signed), "mapping_sha256": receipt.file_digest(mapping),
                "lint_log_sha256": payload["gate_logs"]["lint"], "modules": len(source["modules"])}


def main() -> None:
    env = os.environ
    repo = Path.cwd()
    revision = env["GITHUB_SHA"]
    base = release_base(env["GITHUB_REPOSITORY"], env["GITHUB_EVENT_NAME"], env["GITHUB_REF"],
                        receipt.read_json(Path(env["GITHUB_EVENT_PATH"])))
    reuse = base is not None and math_change(repo, base, revision)
    if reuse:
        result = verify_lint(repo, revision, env["STAGING_PUBLIC_KEY"], json.loads(env["STAGING_PLATFORM"]))
        print("VERIFIED_SIGNED_LINT", json.dumps(result, sort_keys=True))
    with Path(env["GITHUB_OUTPUT"]).open("a") as out:
        out.write(f"reuse={str(reuse).lower()}\n")


if __name__ == "__main__":
    main()
