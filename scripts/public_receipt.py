"""Public verification of a signed, exact Staging audit.

The payload is never trusted before Ed25519 verification. All cached archive
bytes must match the signed full inventory. A miss blocks a public release.
Ordinary development builds can perform their own mathematical checks.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager, nullcontext
import hashlib
import ssl
import threading
import urllib.parse
import json
import os
import tempfile
import http.client
import time
from pathlib import Path
import re
import shutil
import subprocess
import urllib.error
import urllib.request

import verification_receipt as receipt

STAGE = "quantum-atlas-ai/qatlib-staging"
PUBLIC = "quantum-atlas-ai/qatlib"
WORKFLOW_REF = STAGE + "/.github/workflows/build.yml@refs/heads/main"
RECEIPT_BASE = "https://lake-cache.quantum-atlas.ai/verification/" + PUBLIC
RUN_ID = re.compile(r"[1-9][0-9]{0,19}")
MAX_RECEIPT_BYTES = 64 * 1024 * 1024
MAX_ARCHIVE_BYTES = 128 * 1024 * 1024
ARTIFACT_BASE = "https://lake-cache.quantum-atlas.ai/artifacts/" + PUBLIC


def stage_producer(payload: dict) -> dict:
    producer = payload.get("producer")
    if (not isinstance(producer, dict) or set(producer) !=
            {"repo", "ref", "commit", "run", "run_attempt", "workflow_ref"}
            or producer["repo"] != STAGE or producer["ref"] != "refs/heads/main"
            or producer["workflow_ref"] != WORKFLOW_REF
            or not receipt.HEX40.fullmatch(str(producer["commit"]))
            or not RUN_ID.fullmatch(str(producer["run"]))
            or not RUN_ID.fullmatch(str(producer["run_attempt"]))):
        raise ValueError("receipt producer is not the trusted Staging main build workflow")
    return producer


def retry_transport(operation, *args):
    """Retry a bounded number of transient transfers. Never retry invalid evidence."""
    for attempt in range(3):
        try:
            return operation(*args)
        except urllib.error.HTTPError as exc:
            exc.close()
            if exc.code not in (408, 429, 500, 502, 503, 504) or attempt == 2:
                raise
        except (TimeoutError, ConnectionError, http.client.IncompleteRead, urllib.error.URLError):
            if attempt == 2:
                raise
        time.sleep(2**attempt)


class ArchiveConnections:
    """Keep one TLS connection per download worker and only for this inventory."""

    def __init__(self):
        self.host = urllib.parse.urlsplit(ARTIFACT_BASE).hostname
        self.local = threading.local()
        self.sockets = []
        self.lock = threading.Lock()
        self.context = ssl.create_default_context()

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        for connection in self.sockets:
            connection.close()

    @contextmanager
    def open(self, request, *, timeout):
        url = urllib.parse.urlsplit(request.full_url)
        if url.scheme != "https" or url.netloc != self.host:
            raise ValueError("unexpected archive origin")
        connection = getattr(self.local, "connection", None)
        if connection is None:
            connection = http.client.HTTPSConnection(self.host, timeout=timeout, context=self.context)
            self.local.connection = connection
            with self.lock:
                self.sockets.append(connection)
        try:
            connection.request("GET", url.path, headers=dict(request.header_items()))
            with connection.getresponse() as response:
                if response.status != 200:
                    raise urllib.error.HTTPError(request.full_url, response.status, response.reason,
                                                 response.headers, None)
                yield response
        except Exception:
            # Never reuse a stream after a short read, timeout or HTTP error.
            connection.close()
            raise


def use_direct_connections():
    """Leave proxy selection and authentication to the standard opener."""
    host = urllib.parse.urlsplit(ARTIFACT_BASE).hostname
    return not urllib.request.getproxies().get("https") or urllib.request.proxy_bypass(host)


def download_archive(archives: Path, name: str, expected: str, connections=None) -> None:
    if not re.fullmatch(r"[a-f0-9]{16}\.ltar",name) or not receipt.HEX64.fullmatch(expected):
        raise ValueError("invalid signed archive identity")
    target = archives / name
    if target.exists():
        return
    if shutil.disk_usage(archives).free < 2 * 1024**3:
        raise ValueError("insufficient disk for signed archive preflight")
    req = urllib.request.Request(ARTIFACT_BASE + "/" + name.removesuffix(".ltar") + ".art",
                                  headers={"User-Agent":"qatlib-verification"})
    digest=hashlib.sha256()
    total=0
    with tempfile.NamedTemporaryFile(dir=archives,prefix="receipt-",suffix=".pending",delete=False) as out:
        pending=Path(out.name)
        try:
            opener=connections or urllib.request.build_opener(NoRedirect())
            with opener.open(req,timeout=30) as response:
                while data:=response.read(1024*1024):
                    total+=len(data)
                    if total>MAX_ARCHIVE_BYTES:
                        raise ValueError("archive exceeds preflight size limit")
                    digest.update(data)
                    out.write(data)
            out.flush()
            os.fsync(out.fileno())
            if not total or digest.hexdigest()!=expected:
                raise ValueError("downloaded archive differs from signed SHA256")
            # All cooperating CI cache readers use the enclosing .fetch.lock.
            os.replace(pending,target)
        finally:
            if pending.exists():
                pending.unlink()


def fetch_missing_archives(payload: dict, archives: Path, *, workers: int = 12) -> int:
    archives.mkdir(parents=True,exist_ok=True)
    wanted={}
    for row in payload["module_evidence"]:
        name,digest=row["archive"],row["archive_sha256"]
        if name in wanted and wanted[name]!=digest:
            raise ValueError("signed archive name has conflicting identities")
        wanted[name]=digest
    missing=[(name,digest) for name,digest in wanted.items() if not (archives/name).is_file()]
    if not missing:
        return 0
    print("SIGNED_ARCHIVE_COLD_MISSING",len(missing),flush=True)
    direct = len(missing) > 1 and use_direct_connections()
    transport = ArchiveConnections() if direct else nullcontext()
    with transport as connections, ThreadPoolExecutor(max_workers=workers) as pool:
        # First exception cancels work not yet started. Completed work is exact
        # independently verified public archive data, reusable on a later attempt.
        futures=[pool.submit(retry_transport, download_archive, archives, name, digest,
                             connections) for name, digest in missing]
        try:
            for n,future in enumerate(futures,1):
                future.result()
                if n%500==0:
                    print("SIGNED_ARCHIVE_DOWNLOAD_PROGRESS",n,len(missing),flush=True)
        except Exception:
            for future in futures:future.cancel()
            raise
    return len(missing)


def confirm_public_receipt(repo: Path, revision: str, mapping: Path, archives: Path,
                           signed: Path, signature: Path, approved_key: Path,
                           platform: dict, *, allow_download: bool = False) -> dict:
    receipt.exact_checkout(repo, revision)
    source = receipt.source_identity(repo, revision)
    if not isinstance(platform, dict) or set(platform) != {"system", "machine", "libc", "lean_version"}:
        raise ValueError("missing independently approved compiler/platform policy")
    # Key comes from a protected repository variable, not from candidate files.
    receipt.verify_signature(signed, signature, approved_key)
    payload = receipt.read_json(signed)
    producer = stage_producer(payload)
    receipt.verify_payload(payload, source, platform, producer, mapping)
    fetched=fetch_missing_archives(payload,archives) if allow_download else 0
    receipt.verify_payload(payload, source, platform, producer, mapping, archives)
    return {"status": "verified_staging_reuse", "public_commit": revision,
            "public_tree": source["tree"], "input_tree": source["input_tree"],
            "receipt_sha256": receipt.file_digest(signed), "mapping_sha256": receipt.file_digest(mapping),
            "producer": producer, "modules": len(source["modules"]), "platform": platform,
            "downloaded_archives": fetched}


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        raise ValueError("receipt redirects are not accepted")


def read_public_file(url: str, destination: Path, limit: int) -> None:
    opener = urllib.request.build_opener(NoRedirect())
    req = urllib.request.Request(url, headers={"User-Agent": "qatlib-verification"})
    with opener.open(req, timeout=20) as response:
        data = response.read(limit + 1)
    if not data or len(data) > limit:
        raise ValueError("invalid receipt transport size")
    destination.write_bytes(data)


def sign_staging_artifact(evidence: Path, approved_key: str, private_key: str,
                          *, temp_root: Path) -> None:
    signed = evidence / "unsigned-evidence.json"
    payload = receipt.read_json(signed)
    stage_producer(payload)
    if not approved_key.strip() or not private_key.strip():
        raise ValueError("both approved public key and protected signing secret are required")
    with tempfile.TemporaryDirectory(prefix="stage-signing-", dir=temp_root) as name:
        root = Path(name)
        key = root / "private.pem"
        descriptor = os.open(key, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
        with os.fdopen(descriptor, "w") as stream:
            stream.write(private_key)
            if not private_key.endswith("\n"):
                stream.write("\n")
        public = root / "approved.pem"
        public.write_text(approved_key + ("" if approved_key.endswith("\n") else "\n"))
        signature = root / "receipt.sig"
        receipt.sign(signed, key, signature)
        receipt.verify_signature(signed, signature, public)
        (evidence / "receipt.sig").write_bytes(signature.read_bytes())


def main() -> int:
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("repo", "mapping", "archives", "key", "platform", "out"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--revision", required=True)
    p.add_argument("--allow-download",action="store_true")
    a = p.parse_args()
    try:
        if not receipt.HEX40.fullmatch(a.revision):
            raise ValueError("exact Public revision required")
        if not a.key.is_file() or not a.platform.is_file():
            raise ValueError("receipt trust policy unavailable")
        tree = receipt.git(a.repo, "rev-parse", a.revision + "^{tree}").decode().strip()
        if not receipt.HEX40.fullmatch(tree):
            raise ValueError("invalid Public source tree identity")
        destination = a.out.parent
        destination.mkdir(parents=True, exist_ok=True)
        data = destination / "staging-receipt.json"
        signature = destination / "staging-receipt.sig"
        retry_transport(read_public_file, RECEIPT_BASE + "/" + tree + "/receipt.json", data, MAX_RECEIPT_BYTES)
        retry_transport(read_public_file, RECEIPT_BASE + "/" + tree + "/receipt.sig", signature, 128)
        result = confirm_public_receipt(a.repo, a.revision, a.mapping, a.archives,
                                        data, signature, a.key, receipt.read_json(a.platform), allow_download=a.allow_download)
        a.out.write_bytes(receipt.canonical(result))
        print("VERIFIED_STAGING_RECEIPT_REUSED", json.dumps(result, sort_keys=True))
        return 0
    except (ValueError, OSError, KeyError, TypeError, subprocess.SubprocessError) as error:
        # This is explicitly a cache miss, never a successful mathematical gate.
        print("STAGING_RECEIPT_UNAVAILABLE", type(error).__name__)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
