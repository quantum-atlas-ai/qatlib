"""Identify mathematical release revisions that can support a portal-only deployment.

The first-parent tree delta of every intervening commit must be portal-only.
Unknown files (including build inputs and bibliography) require an exact pair.
"""
from __future__ import annotations

import argparse
from pathlib import Path, PurePosixPath
import subprocess


PORTAL_FILES = frozenset({
    "README.md", "README.en.md", "CONTRIBUTING.md", "CONTRIBUTING.en.md",
    "CHANGELOG.md", "scripts/README.md", "scripts/README.en.md",
    "scripts/build_live_portal.py", "scripts/build_site.py", "scripts/portal_revisions.py",
    "scripts/test_live_portal.py", "scripts/test_site_source.py",
    "scripts/test_paper_explorer.py", ".github/workflows/docs.yml",
})
ASSET_SUFFIXES = frozenset({".css", ".js", ".json", ".html", ".svg", ".png", ".ico", ".jpg", ".webp", ".woff", ".woff2", ".md"})


def is_portal_path(path: str) -> bool:
    if path in PORTAL_FILES:
        return True
    p = PurePosixPath(path)
    # Retiring derived per-directory indexes does not change Lean sources.
    if path.startswith("Qatlib/") and p.name == "README.md":
        return True
    if path.startswith(".agents/skills/qatlib-public-paper-intake/"):
        return p.suffix.lower() in {".md", ".txt", ".py"}
    return (
        path.startswith(("docs/", "scripts/site/", ".github/assets/"))
        and p.suffix.lower() in ASSET_SUFFIXES
    )


def git(repo: Path, *args: str) -> bytes:
    return subprocess.check_output(["git", "-C", str(repo), *args])


def eligible_revisions(repo: Path, head: str = "HEAD"):
    """Yield HEAD, then exact first-parent ancestors across safe tree deltas."""
    rev = git(repo, "rev-parse", head).decode().strip()
    while True:
        yield rev
        parents = git(repo, "rev-list", "--parents", "-n", "1", rev).decode().split()
        if len(parents) < 2:
            return
        parent = parents[1]
        # --no-renames checks both the old and new path of a rename.
        changed = git(repo, "diff", "--name-only", "--no-renames", "-z", parent, rev)
        if not all(is_portal_path(p.decode("utf-8", "surrogateescape")) for p in changed.split(b"\0") if p):
            return
        rev = parent


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path("."))
    parser.add_argument("--head", default="HEAD")
    args = parser.parse_args()
    for revision in eligible_revisions(args.repo, args.head):
        print(revision)
