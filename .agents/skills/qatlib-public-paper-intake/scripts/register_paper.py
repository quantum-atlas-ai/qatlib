#!/usr/bin/env python3
"""Prepare a review-only v4 paper proposal or refresh the single Qatlib aggregate."""

import argparse
import hashlib
import json
import os
import subprocess
import tempfile
from contextlib import contextmanager
from pathlib import Path

from choose_paper import paired_store, verify_paired_checkout


@contextmanager
def registration_lock(repo):
    """Serialize catalog updates within this worktree, including recovery after an interrupted writer."""
    directory = subprocess.check_output(
        ["git", "-C", str(repo), "rev-parse", "--absolute-git-dir"], text=True
    ).strip()
    with (Path(directory) / "qatlib-paper-registration.lock").open("a+b") as lock:
        if os.name == "nt":
            import msvcrt

            lock.seek(0)
            msvcrt.locking(lock.fileno(), msvcrt.LK_LOCK, 1)
        else:
            import fcntl

            fcntl.flock(lock, fcntl.LOCK_EX)
        yield  # Closing the file releases the OS lock, including when a writer exits early.


def aggregate(repo, name, source_dir):
    root = repo / source_dir / name
    destination = root.with_suffix(".lean")
    lines = destination.read_text(encoding="utf-8").splitlines(keepends=True)
    prefix = "public import " + name + "."
    indices = [i for i, line in enumerate(lines) if line.startswith(prefix)]
    if not indices or len(indices) != indices[-1] - indices[0] + 1:
        raise ValueError(f"Expected one contiguous generated import list in {destination.name}.")
    leaves = sorted(".".join(p.relative_to(root.parent).with_suffix("").parts) for p in root.rglob("*.lean"))
    imports = [f"public import {mod}\n" for mod in leaves]
    return destination, "".join(lines[: indices[0]] + imports + lines[indices[-1] + 1 :])


def refresh_imports(repo):
    """Lean aggregate files only; Metadata v4 is never written in Qatlib."""
    for dest,contents in (aggregate(repo, "Qatlib", "."),):
        if dest.read_text(encoding="utf-8")!=contents:
            with tempfile.NamedTemporaryFile("w",dir=dest.parent,encoding="utf-8",delete=False) as tmp:
                tmp.write(contents)
                tmp.flush()
                os.chmod(tmp.name,dest.stat().st_mode & 0o777)
            os.replace(tmp.name,dest)
            print(dest.relative_to(repo))


def verify_source(paper, source, scope, supplements):
    """Verify exact original bytes; human review attests completeness of the edition."""
    if scope != "full" or not source:
        raise ValueError("Complete fixed original required; abstract-only is not accepted")
    def sha(path):
        h = hashlib.sha256()
        with Path(path).open("rb") as stream:
            for block in iter(lambda: stream.read(1024 * 1024), b""):
                h.update(block)
        return h.hexdigest()
    if sha(source) != paper["source"]["sha256"]:
        raise ValueError("Fixed source bytes differ from the Paper digest")
    expected = sorted(item["sha256"] for item in paper["source"].get("supplements", []))
    if sorted(sha(path) for path in supplements) != expected:
        raise ValueError("Fixed source supplements differ from the Paper digests")


def register_v4(repo, key, paper, metadata_root, registry_path, proposal_out, source, scope, supplements):
    if not key or paper.get("id")!=key:
        raise ValueError("Paper ID differs from the requested stable key")
    verify_source(paper, source, scope, supplements)
    metadata_root,base=verify_paired_checkout(metadata_root)
    store=paired_store(metadata_root,base)
    from qatlib_metadata.declarations import load_verified_registry
    from qatlib_metadata.proposal import make_intake_proposal
    from qatlib_metadata.common import atomic_write
    current=subprocess.check_output(["git","-C",str(repo),"rev-parse","HEAD"],text=True).strip()
    relevant = ("Qatlib", "Qatlib.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json")
    if (subprocess.check_output(["git", "-C", str(repo), "diff", "--name-only", "HEAD", "--", *relevant], text=True).strip()
            or subprocess.check_output(["git", "-C", str(repo), "ls-files", "--others", "--", *relevant], text=True).strip()):
        raise ValueError("Commit and test the actual Lean code before preparing Metadata")
    registry=load_verified_registry(registry_path,repo)
    if registry["manifest"]["commit"]!=current:
        raise ValueError("Actual compiled registry must pin tested candidate HEAD")
    expected={path for path in subprocess.check_output(["git","-C",str(repo),"ls-tree","-r","--name-only",current,"Qatlib/Papers/"+key],text=True).splitlines() if path.endswith(".lean")}
    actual={m["file"] for m in registry["manifest"]["modules"] if m["file"].startswith("Qatlib/Papers/"+key+"/")}
    if not expected or expected!=actual:
        raise ValueError("Compiled registry omits one or more Paper module files")
    if Path(proposal_out).resolve().is_relative_to(repo):
        raise ValueError("Metadata proposals belong outside the Lean checkout")
    if subprocess.run(["git","-C",str(repo),"merge-base","--is-ancestor",base,current],check=False).returncode:
        raise ValueError("Paired Metadata base is not an ancestor of the tested code")
    if Path(proposal_out).exists():raise ValueError("Choose a fresh proposal output path")
    proposal=make_intake_proposal(store,paper,registry,candidate_commit=current)
    atomic_write(Path(proposal_out),proposal)
    print(proposal_out)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--key", help="Stable Metadata v4 Paper ID")
    parser.add_argument("--record", type=Path, help="Complete v4 Paper JSON record")
    parser.add_argument("--metadata-root",type=Path)
    parser.add_argument("--registry",type=Path,help="Actual compiled declaration registry pinned to tested HEAD")
    parser.add_argument("--proposal-out",type=Path,help="Review-only v4 proposal outside Lean checkout")
    parser.add_argument("--source", type=Path, help="Exact full original source read by the contributor")
    parser.add_argument("--source-scope", choices=("full", "abstract"), help="Human attestation of complete original")
    parser.add_argument("--supplement", type=Path, action="append", default=[], help="Exact original supplement (repeatable)")
    parser.add_argument("--refresh-imports-only",action="store_true")
    args = parser.parse_args()
    try:
        repo = args.repo.resolve()
        if args.refresh_imports_only:
            with registration_lock(repo):
                refresh_imports(repo)
        else:
            if not all((args.key, args.record, args.metadata_root, args.registry, args.proposal_out, args.source, args.source_scope)):
                raise ValueError("Metadata v4 needs --key --record --metadata-root --registry --proposal-out --source --source-scope full; use --refresh-imports-only before testing Lean")
            record = json.loads(args.record.read_text(encoding="utf-8"))
            register_v4(repo, args.key, record, args.metadata_root, args.registry, args.proposal_out, args.source, args.source_scope, args.supplement)
    except (TypeError, ValueError, OSError, KeyError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f"Registration failed: {exc}\n")


if __name__ == "__main__":
    main()
