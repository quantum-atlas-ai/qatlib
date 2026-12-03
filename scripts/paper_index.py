# Copyright (c) 2026 Qatlib Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Build the release bibliography's direct theorem-reference index."""
from __future__ import annotations

import gzip
import hashlib
import json
import re
from pathlib import Path
import subprocess
import zipfile


def arxiv_reference(identity: dict) -> str:
    """Resolve both stored version conventions against the stable arXiv identifier."""
    identifier = identity.get("arxiv_id", "")
    version = identity.get("arxiv_version_used", "")
    if re.fullmatch(r"v?\d+", version or ""):
        return re.sub(r"v\d+$", "", identifier) + "v" + version.lstrip("v") if identifier else ""
    return version or identifier


def identifiers(doi: str, arxiv: str) -> set[tuple[str, str]]:
    ids = set()
    if doi:
        ids.add(("doi", doi.strip().lower().removeprefix("https://doi.org/")))
    if arxiv:
        ids.add(("arxiv", re.sub(r"v\d+$", "", arxiv.strip().lower())))
    return ids


def load_graph(asset: Path) -> dict:
    with asset.open("rb") as stream:
        if stream.peek(2).startswith(b"\x1f\x8b"):
            with gzip.GzipFile(fileobj=stream) as decoded:
                return json.load(decoded)
        return json.load(stream)


def release_revision(repo: Path, expected: str | None) -> str | None:
    """Only attach a release revision when building from its clean checkout."""
    if expected is None:
        return None
    actual = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()
    if actual != expected:
        raise ValueError(f"Expected release {expected}, checked out {actual}")
    # A reused Docs checkout may contain an untracked module or guide.
    status = subprocess.check_output(["git", "-C", str(repo), "status", "--porcelain",
                                      "--untracked-files=all", "--", "Qatlib", "metadata", "docs",
                                      "scripts", ".agents/skills", ".github/assets", "README*",
                                      "CONTRIBUTING*", "CHANGELOG.md", "CITATION.cff", "Qatlib.lean", "lean-toolchain",
                                      "lake*.toml", "lake-manifest.json", "docbuild/lake*", ".github/workflows/docs.yml"])
    if status:
        raise ValueError("Release documentation inputs differ from the checked-out revision")
    return actual


def project_catalog(records: dict, graph: dict | None, asset: Path | None, revision: str | None,
                    *, repository: str | None = None, modules_info: list | None = None) -> dict:
    """Count actual references and retain a declaration pair witnessing each unit-level edge."""
    papers = {}
    for key, row in sorted(records.items()):
        papers[key] = {k: row[k] for k in ("title", "authors", "year", "arxiv_id", "arxiv_version_used", "doi")
                       if row.get(k)}
        papers[key]["concepts"] = {}
    concepts = {}
    source_lines = {(m["path"].removesuffix(".lean"), declaration["fqn"]): declaration["line"]
                    for m in modules_info or [] for declaration in m["declarations"]}
    def witness(name: str, module: str) -> list:
        return [name, module, source_lines.get((module, name))]

    if graph is not None:
        if graph.get("version") != 1:
            raise ValueError("Unsupported theorem dependency graph version")
        modules = [module[0] for module in graph.get("modules", [])]
        locations = [tuple(path.split("/")[1:3]) for path in modules]
        nodes = graph.get("nodes", [])
        for name, module, refs in nodes:
            layer, unit = locations[module]
            if layer == "Papers" and unit in papers:
                edges = papers[unit]["concepts"]
            elif layer == "Concepts":
                edges = concepts.setdefault(unit, {})
            else:
                continue
            for ref in refs:
                target, target_module, _ = nodes[ref]
                target_layer, target_unit = locations[target_module]
                if target_layer != "Concepts" or (layer == "Concepts" and target_unit == unit):
                    continue
                if target_unit not in edges:
                    edges[target_unit] = {"count": 0, "from": witness(name, modules[module]),
                                          "to": witness(target, modules[target_module])}
                edges[target_unit]["count"] += 1
    return {"version": 1, "revision": revision, "repository": repository,
            "graphSha256": hashlib.sha256(asset.read_bytes()).hexdigest() if asset is not None else None,
            "papers": papers, "concepts": concepts}


def package_intake(repo: Path, out: Path, revision: str | None) -> str | None:
    """Ship the skill, its scripts and examples together, using tracked files for releases."""
    source = repo / ".agents/skills/qatlib-public-paper-intake"
    if not (source / "SKILL.md").is_file():
        return None
    if revision:
        entries = subprocess.check_output(
            ["git", "-C", str(repo), "ls-tree", "-rz", "--name-only", revision, "--",
             source.relative_to(repo).as_posix()])
        files = [repo / n.decode("utf-8") for n in entries.split(b"\0") if n]
    else:
        files = sorted(p for p in source.rglob("*")
                       if p.is_file() and not any(s.startswith(".") or s == "__pycache__"
                                                  for s in p.relative_to(source).parts) and p.suffix != ".pyc")
    dest = out / "assets/skills"
    dest.mkdir(parents=True, exist_ok=True)
    archive = dest / (source.name + ".zip")
    with zipfile.ZipFile(archive, "w") as bundle:
        for path in files:
            if path.is_symlink():
                raise ValueError(f"Expected a regular skill file: {path.relative_to(repo)}")
            name = path.relative_to(source.parent).as_posix()
            data = path.read_bytes()
            target = dest / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
            info = zipfile.ZipInfo(name)  # Fixed timestamp for reproducible downloads.
            info.create_system = 3
            info.external_attr = (0o100755 if path.stat().st_mode & 0o111 else 0o100644) << 16
            bundle.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED)
    return archive.relative_to(out).as_posix()
