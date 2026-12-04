#!/usr/bin/env python3
"""Keep interrupted doc-gen4 work outside a self-hosted runner's Git checkout."""
from pathlib import Path
import argparse
import sqlite3
import subprocess
import tempfile

import docs_cache as cache


def markers(build: Path, expected: str) -> set[str]:
    stamp = build / "analysis-input.sha256"
    if not stamp.is_file() or stamp.read_bytes() != expected.encode("ascii"):
        return set()
    if not (build / "api-docs.db").is_file():
        return set()
    return {p.stem for p in (build / "doc-data").glob("*.doc")
            if p.is_file() and not p.stem.startswith("core-")}


def valid_pair(build: Path, names: set[str]) -> bool:
    if not names:
        return False
    try:
        with cache.database(build / "api-docs.db") as db:
            cache.assert_analysis_schema(db)
            return (db.execute("PRAGMA quick_check").fetchone() == ("ok",)
                    and names.issubset(row[0] for row in db.execute("SELECT name FROM modules")))
    except (sqlite3.DatabaseError, RuntimeError):
        return False


def transfer(source: Path, target: Path, expected: str, *, restoring: bool) -> None:
    names = markers(source, expected)
    if not valid_pair(source, names):
        print("No matching, consistent checkpoint available")
        return
    if (restoring and valid_pair(target, markers(target, expected))
            and (target / "api-docs.db").stat().st_mtime_ns >= (source / "api-docs.db").stat().st_mtime_ns):
        print("Using the current workspace checkpoint")
        return
    # The caller holds the runner's Docs lock, so no module is updating SQLite
    # or its Lake markers. Keep the source until the staged copy is complete.
    with cache.database(source / "api-docs.db") as db:
        cache.checkpoint(db)
    target.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=target.parent, prefix=".doc-resume-") as scratch:
        temporary = Path(scratch)
        incoming = temporary / "incoming"
        incoming.mkdir()
        subprocess.run(["cp", "-a", "--reflink=auto", "--", source / "api-docs.db",
                        source / "doc-data", source / "analysis-input.sha256", incoming], check=True)
        if restoring:
            # Keep other docbuild outputs. The existing preparation routine checks
            # the stamp and database/markers again before letting Lake resume.
            assert target == cache.BUILD
            cache.reset_analysis()
            target.mkdir(parents=True, exist_ok=True)
            for name in ("api-docs.db", "doc-data", "analysis-input.sha256"):
                (incoming / name).rename(target / name)
        else:
            if target.exists():
                target.rename(temporary / "previous")
            try:
                incoming.rename(target)
            except OSError:
                if (temporary / "previous").exists():
                    (temporary / "previous").rename(target)
                raise
    print(f"Copied doc-gen4 checkpoint for {expected} with {len(names)} module markers")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("save", "restore"))
    parser.add_argument("location", type=Path)
    args = parser.parse_args()
    _, fingerprint, _ = cache.identity()
    if args.action == "save":
        transfer(cache.BUILD, args.location, fingerprint, restoring=False)
    else:
        transfer(args.location, cache.BUILD, fingerprint, restoring=True)
