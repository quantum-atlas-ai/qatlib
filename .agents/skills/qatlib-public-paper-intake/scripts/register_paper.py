#!/usr/bin/env python3
"""Register a paper's public modules and refresh the two sorted Lean import lists."""

import argparse
import json
import os
import re
import subprocess
import tempfile
from contextlib import contextmanager
from pathlib import Path

from choose_paper import identity, title_key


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


def edition(work, value):
    text = str(value).strip().lower()
    number = re.fullmatch(r"v?([1-9]\d*)", text)
    if number:
        return "v" + number[1]
    kind, paper_id, version = identity(text)
    if kind != "arxiv" or paper_id != work or not version:
        raise ValueError(f"Expected a fixed edition of {work}, found {value!r}.")
    return version


def register(repo, key, record):
    index = repo / "metadata/papers.json"
    catalog = json.loads(index.read_text(encoding="utf-8"))
    if not isinstance(record, dict) or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", key):
        raise ValueError("Use a paper key such as Grover96 and a JSON object as the record.")
    fields = {"title", "authors", "year", "arxiv_id", "arxiv_version_used", "doi", "modules"}
    if unknown := record.keys() - fields:
        raise ValueError(f"Unrecognized public fields: {sorted(unknown)}")
    old = catalog.get(key, {})
    merged = {**old, **record}
    if not isinstance(merged.get("title"), str) or not merged["title"].strip():
        raise ValueError("A paper needs its published title.")
    if (
        not isinstance(merged.get("authors"), list)
        or not merged["authors"]
        or not all(isinstance(author, str) and author.strip() for author in merged["authors"])
    ):
        raise ValueError("Supply the authors as a nonempty list of names.")
    if not re.fullmatch(r"\d{4}", str(merged.get("year", ""))):
        raise ValueError("Supply a four-digit publication year.")
    merged["year"] = str(merged["year"])
    if old and title_key(old["title"]) != title_key(merged["title"]):
        raise ValueError(f"The existing key {key} has a different title. Check its work identity.")
    for field, kind in [("arxiv_id", "arxiv"), ("doi", "doi")]:
        if field not in record:
            continue
        tag, value, version = identity(record[field])
        if tag != kind:
            raise ValueError(f"Invalid {field}.")
        if old.get(field) and identity(old[field])[1] != value:
            raise ValueError(f"{key} is registered to a different {field}.")
        merged[field] = value
        if kind == "arxiv" and version:
            if "arxiv_version_used" in record and edition(value, record["arxiv_version_used"]) != version:
                raise ValueError("The arXiv ID and stated edition disagree.")
            merged["arxiv_version_used"] = value + version
    if "arxiv_version_used" in merged:
        if not merged.get("arxiv_id"):
            raise ValueError("An arXiv edition needs its work ID.")
        work = identity(merged["arxiv_id"])[1]
        version = edition(work, merged["arxiv_version_used"])
        if old.get("arxiv_version_used"):
            if edition(work, old["arxiv_version_used"]) != version:
                raise ValueError(
                    f"{key} already pins another edition. Extend its modules and cite the additional edition in the new source and PR."
                )
            merged["arxiv_version_used"] = old["arxiv_version_used"]
        else:
            merged["arxiv_version_used"] = work + version
    for other_key, other in catalog.items():
        if other_key == key:
            continue
        same_id = any(
            merged.get(f) and other.get(f) and identity(merged[f])[:2] == identity(other[f])[:2]
            for f in ("arxiv_id", "doi")
        )
        if same_id or title_key(merged["title"]) == title_key(other["title"]):
            raise ValueError(f"This work already has the catalog key {other_key}. Inspect that entry.")
    modules = record.get("modules")
    if not isinstance(modules, list) or not modules:
        raise ValueError("Supply at least one paper module path.")
    for path in modules:
        p = Path(path)
        if (
            len(p.parts) < 4
            or p.parts[:3] != ("Qatlib", "Papers", key)
            or ".." in p.parts
            or p.suffix != ".lean"
            or not (repo / p).is_file()
        ):
            raise ValueError(f"Expected an existing Qatlib/Papers/{key}/.../*.lean file: {path!r}")
    merged["modules"] = sorted(set(old.get("modules", [])) | set(modules))
    catalog[key] = merged
    changes = {index: json.dumps(catalog, indent=2, sort_keys=True, ensure_ascii=False) + "\n"}
    changes.update([aggregate(repo, "Qatlib", "."), aggregate(repo, "QatlibTests", "verification")])
    for dest, contents in changes.items():
        if dest.read_text(encoding="utf-8") == contents:
            continue
        # Each complete file replaces its predecessor. A retry regenerates any remaining files.
        with tempfile.NamedTemporaryFile("w", dir=dest.parent, encoding="utf-8", delete=False) as tmp:
            try:
                tmp.write(contents)
                tmp.flush()
                os.chmod(tmp.name, dest.stat().st_mode & 0o777)
                tmp.close()
                os.replace(tmp.name, dest)
            finally:
                Path(tmp.name).unlink(missing_ok=True)
        print(dest.relative_to(repo))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--key", required=True, help="Existing or new public paper catalog key")
    parser.add_argument("--record", required=True, type=Path, help="UTF-8 JSON fields and module paths")
    args = parser.parse_args()
    try:
        repo = args.repo.resolve()
        record = json.loads(args.record.read_text(encoding="utf-8"))
        with registration_lock(repo):
            register(repo, args.key, record)
    except (TypeError, ValueError, OSError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f"Registration failed: {exc}\n")


if __name__ == "__main__":
    main()
