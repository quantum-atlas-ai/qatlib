#!/usr/bin/env python3
"""Select or look up a paper against a committed public Qatlib snapshot."""

import argparse
import hashlib
import json
import re
import secrets
import subprocess
import unicodedata
from pathlib import Path
from urllib.parse import unquote, urlsplit

SKILL = Path(__file__).resolve().parents[1]
POOL = Path(".agents/skills/qatlib-public-paper-intake/references/candidates.txt")
ARXIV = re.compile(r"(?P<work>[a-z][a-z0-9.-]*/\d{7}|\d{4}\.\d{4,5})(?P<version>v[1-9]\d*)?", re.IGNORECASE)
DOI = re.compile(r"10\.\d{4,9}/\S+", re.IGNORECASE)
METHOD = "sha256-min-v1"


def identity(text):
    value = text.strip()
    link = urlsplit(value)
    if link.scheme in ("http", "https"):
        path = unquote(link.path).strip("/")
        if link.hostname in ("arxiv.org", "www.arxiv.org", "export.arxiv.org"):
            prefix, _, value = path.partition("/")
            if prefix not in ("abs", "pdf"):
                raise ValueError("Use an arXiv abstract or PDF URL.")
            value = value.removesuffix(".pdf")
        elif link.hostname in ("doi.org", "dx.doi.org"):
            value = path
        else:
            raise ValueError("Supply an arXiv ID, DOI, or paper title for this URL.")
    value = re.sub(r"^(?:arxiv|doi):\s*", "", value, flags=re.IGNORECASE)
    match = ARXIV.fullmatch(value)
    if match:
        work = match["work"].lower()
        # Older URLs can spell the subject class alongside the archive, e.g. math.CO/0205187.
        if "/" in work:
            archive, number = work.split("/")
            work = archive.split(".")[0] + "/" + number
        return "arxiv", work, (match["version"] or "").lower()
    if DOI.fullmatch(value):
        return "doi", value.casefold(), ""
    if (
        not value
        or link.scheme.lower() in ("http", "https", "arxiv", "doi")
        or re.match(r"^\d{4}\.\d", value)
    ):
        raise ValueError(f"Invalid paper identifier: {text!r}")
    return "title", value, ""


def read_ids(text):
    ids = set()
    for line_no, line in enumerate(text.splitlines(), 1):
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        kind, work, _ = identity(line)
        if kind != "arxiv":
            raise ValueError(f"Expected an arXiv work ID on line {line_no}: {line!r}")
        ids.add(work)
    return ids


def fingerprint(ids):
    return hashlib.sha256("".join(item + "\n" for item in sorted(ids)).encode()).hexdigest()


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True, encoding="utf-8").strip()


def title_key(value):
    return "".join(c for c in unicodedata.normalize("NFKC", value).casefold() if c.isalnum())


def lookup(repo, base, catalog, selected):
    kind, work, version = selected
    indexed = []
    for key, paper in catalog.items():
        if kind == "arxiv":
            match = paper.get("arxiv_id") and identity(paper["arxiv_id"])[:2] == (kind, work)
        elif kind == "doi":
            match = paper.get("doi") and identity(paper["doi"])[:2] == (kind, work)
        else:
            match = title_key(paper["title"]) == title_key(work) or key.casefold() == work.casefold()
        if match:
            indexed.append({"key": key, "title": paper["title"], "modules": paper["modules"]})

    # A mention is a lead. Catalog records separately identify the claimed paper and its modules.
    terms = [work]
    if kind == "arxiv" and "/" in work:
        archive, number = work.split("/")
        pattern = re.escape(archive) + r"(\.[[:alnum:]-]+)?/" + number + r"(v[0-9]+)?([^[:alnum:]]|$)"
    elif kind == "arxiv":
        pattern = re.escape(work) + r"(v[0-9]+)?([^[:alnum:]]|$)"
    else:
        pattern = None
    if indexed:
        terms.extend(p["title"] for p in indexed if p["title"])
    git_args = ["git", "-C", str(repo), "grep", "-Iil", "-E" if pattern else "-F"]
    for term in terms:
        git_args.extend(["-e", pattern if pattern and term == work else re.escape(term) if pattern else term])
    hits = subprocess.run(
        [*git_args, base, "--", "Qatlib/**/*.lean", "docs/references.bib"],
        check=False,
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    if hits.returncode not in (0, 1):
        raise ValueError(hits.stderr.strip() or "Could not search the selected public tree.")
    files = [line.removeprefix(base + ":") for line in hits.stdout.splitlines()]
    result = {
        "kind": kind,
        "query": work + version,
        "indexed": indexed,
        "source_mentions": [p for p in files if p.endswith(".lean")],
        "bibliography_mention": "docs/references.bib" in files,
    }
    if kind == "arxiv":
        result.update(arxiv_id=work, url="https://arxiv.org/abs/" + work + version)
    elif kind == "doi":
        result["url"] = "https://doi.org/" + work
    return result


def bundled_pool(repo, base):
    # A released checkout carries its own pool. A standalone copy also works on older releases.
    file_at_base = f"{base}:{POOL.as_posix()}"
    exists = subprocess.run(
        ["git", "-C", str(repo), "cat-file", "-e", file_at_base], check=False, stderr=subprocess.DEVNULL
    )
    if exists.returncode == 0:
        return read_ids(git(repo, "show", file_at_base))
    return read_ids((SKILL / "references/candidates.txt").read_text(encoding="utf-8"))


def verify_paired_checkout(root, public_commit=None):
    """Check the entire tracked Git checkout before importing the Metadata package."""
    root = Path(root).resolve()
    if Path(git(root, "rev-parse", "--show-toplevel")).resolve() != root:
        raise ValueError("Metadata root must be its own Git checkout")
    if (git(root, "status", "--porcelain=v1", "--untracked-files=all")
            or git(root, "ls-files", "--others", "--", "metadata")):
        # Data records are authoritative even when a local ignore rule hides
        # an extra file from ordinary Git status; reject it before import.
        raise ValueError("Metadata checkout contains tracked or untracked changes")
    head=git(root, "rev-parse", "HEAD")
    if public_commit is None:
        tags=[name for name in git(root, "tag", "--points-at", head).splitlines()
              if re.fullmatch(r"qatlib-[0-9a-f]{40}", name)]
        if len(tags)!=1:
            raise ValueError("Metadata checkout must select exactly one Public pairing tag")
        public_commit=tags[0].removeprefix("qatlib-")
    tag = "refs/tags/qatlib-" + public_commit
    if git(root, "rev-parse", "--verify", tag + "^{commit}") != head:
        raise ValueError("Metadata checkout does not match its exact Public pairing tag")
    return root,public_commit


def paired_store(root, public_commit):
    """Read only an exact, immutable public Metadata pairing checkout."""
    root,public_commit=verify_paired_checkout(root,public_commit)
    from qatlib_metadata.store import MetadataStore
    return MetadataStore.open(root, {"public_commit": public_commit})


def select(args):
    replay = None
    if args.replay:
        replay = json.loads(args.replay.read_text(encoding="utf-8"))
        if replay.get("method") != METHOD or replay.get("mode") != "random":
            raise ValueError("Expected a random draw receipt from this selector.")
        if args.seed is not None or args.exclude or args.revision:
            raise ValueError("Replay uses the revision, seed and exclusions in the receipt.")
        if replay["pool"] == "external" and not args.pool:
            raise ValueError("For a custom draw, pass the original --pool file on replay.")
    revision = replay["base"] if replay else args.revision or "HEAD"
    base = git(args.repo, "rev-parse", "--verify", "--end-of-options", revision + "^{commit}")
    root = getattr(args, "metadata_root", None)
    if root is None:
        raise ValueError("This release requires --metadata-root at the exact published Metadata tag qatlib-" + base)
    store=paired_store(root,base)
    from qatlib_metadata.reader_view import make_reader_view, bibliography_view
    catalog = bibliography_view(make_reader_view(store))
    if args.paper is not None:
        if args.seed is not None or args.pool or args.exclude:
            raise ValueError("Selection by paper takes no random-draw options.")
        return {"mode": "specified", "base": base, **lookup(args.repo, base, catalog, identity(args.paper))}
    pool = read_ids(args.pool.read_text(encoding="utf-8")) if args.pool else bundled_pool(args.repo, base)
    excluded = set()
    if replay:
        excluded = set(replay["exclusions"])
    elif args.exclude:
        excluded = read_ids(args.exclude.read_text(encoding="utf-8"))
    registered = {identity(p["arxiv_id"])[1] for p in catalog.values() if p.get("arxiv_id")}
    eligible = pool - excluded - registered
    if not eligible:
        raise ValueError("No eligible papers remain in this pool at this revision.")
    seed = replay["seed"] if replay else args.seed
    if seed is None:
        seed = secrets.token_hex(16)
    chosen = min(eligible, key=lambda work: (hashlib.sha256((seed + "\0" + work).encode()).digest(), work))
    receipt = {
        "mode": "random",
        "method": METHOD,
        "base": base,
        "seed": seed,
        "pool": replay["pool"] if replay else ("external" if args.pool else "bundled"),
        "pool_sha256": fingerprint(pool),
        "pool_count": len(pool),
        "exclusions": sorted(excluded),
        "eligible_sha256": fingerprint(eligible),
        "eligible_count": len(eligible),
        **lookup(args.repo, base, catalog, ("arxiv", chosen, "")),
    }
    if replay is not None and replay != receipt:
        raise ValueError("The pool, draw or lookup differs from the saved receipt.")
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--paper", help="arXiv ID/URL, DOI, catalog key or title")
    mode.add_argument("--replay", type=Path, help="Saved random draw JSON")
    parser.add_argument("--revision", help="Public commit or ref; default HEAD")
    parser.add_argument("--metadata-root", type=Path, help="Exact external Metadata v4 checkout for selected Public revision")
    parser.add_argument("--pool", type=Path, help="Custom UTF-8 file of arXiv IDs, one per line")
    parser.add_argument("--exclude", type=Path, help="arXiv IDs to omit from this draw")
    parser.add_argument("--seed", help="Reproducible draw seed; generated when omitted")
    try:
        print(json.dumps(select(parser.parse_args()), ensure_ascii=False, indent=2))
    except (KeyError, TypeError, ValueError, OSError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f"Paper selection failed: {exc}\n")


if __name__ == "__main__":
    main()
