"""Build a light, bilingual portal; all research data is loaded from pinned GitHub Metadata."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from collections import Counter, defaultdict
import hashlib
import html
import json
from pathlib import Path
import re
import posixpath
import shutil
import subprocess
import time
from urllib.error import HTTPError
from urllib.parse import unquote, quote
from urllib.request import urlopen

import build_site as site
from portal_revisions import eligible_revisions, is_portal_path



SOURCE_INDEX = site.SITE_ASSETS / "paper-sources.json"
ASSESSMENTS = {"confirmed", "documented", "no_defect"}


def transfer_table():
    """Historical core identities, with aliases only where a destination key changed."""
    rows = json.loads((site.SITE_ASSETS / "paper-transfers.json").read_bytes())
    targets = set()
    for key, target in rows.items():
        name, paper = target["repository"], target["paper"]
        if (not re.fullmatch("Qatlib[A-Za-z]+", name)
                or not all(re.fullmatch("[A-Za-z0-9_]+", k) for k in (key, paper))
                or any(not re.fullmatch("[0-9a-f]{64}", target[k]) for k in ("source_sha256", "archive_sha256"))
                or (name, paper) in targets):
            raise ValueError(f"Invalid or duplicate paper destination for {key}")
        for provider, owner, _ in target.get("providers", {}).values():
            if not re.fullmatch("Qatlib[A-Za-z]*", provider) or not re.fullmatch("[A-Za-z0-9_]+", owner):
                raise ValueError(f"Invalid theorem provider for {key}")
        targets.add((name, paper))
    return rows


def incoming_transfers(name, rows):
    return {k: t for k, t in rows.items() if t["repository"] == name}


def transfer_receipt(row, incoming):
    """Attach the review to one tag, one commit and one exact transfer plan."""
    data = [row.get("tag"), row["revision"], incoming, row.get("external_coverage", {})]
    return hashlib.sha256(json.dumps(data, sort_keys=True).encode()).hexdigest()


def external_coverage(original, current, providers):
    """Show a historical grade only when every old witness lives in a different repository."""
    evidence = {}
    for dim, record in original.get("coverage_claims", {}).items():
        local = current.get(dim, {})
        links = list(dict.fromkeys(r["fqn"] for r in record.get("covered_by", [])))
        if (local.get("rank") == "D" and not local.get("covered_by")
                and record["rank"] in {"C", "C-"} and links and all(f in providers for f in links)):
            evidence[dim] = {"rank": record["rank"], "witnesses": links}
    return evidence


def check_received(key, target, paper):
    """Require the original edition and all public claim, supplement and erratum anchors."""
    if paper["id"] != target["paper"] or paper["source"]["sha256"] != target["source_sha256"]:
        raise ValueError(f"Paper identity changed while receiving {key}")
    aliases = target.get("anchors", {})
    for field in ("claims", "supplemental_results", "errata"):
        keys = {item["id"] for item in paper[field]}
        expected = [aliases.get(old, old) for old in target[field]]
        if len(set(expected)) != len(expected) or set(expected) - keys:
            raise ValueError(f"Missing or ambiguous {field} while receiving {key}")
    anchors = {item["id"] for field in ("claims", "supplemental_results", "errata") for item in paper[field]}
    anchors.update(b["fqn"] for b in paper["theorem_bindings"])
    anchors.update(b["fqn"] for e in paper["errata"] for b in e.get("lean_evidence", []))
    if set(aliases.values()) - anchors:
        raise ValueError(f"Unresolved alias while receiving {key}")


def resolve_transfers(sources, current, table):
    """Activate routes only after the core cutover and independently validated target tags."""
    departed = table.keys() - set(current)
    if not departed:
        return {}
    if len(departed) != len(table):
        raise ValueError("Incomplete paper cutover between core and domain libraries")
    for name in sorted({t["repository"] for t in table.values()}):
        row = sources.get(name)
        if (not row or not row.get("tag")
                or row.get("transfer_receipt") != transfer_receipt(row, incoming_transfers(name, table))):
            raise ValueError(f"Missing verified paper transfer receipt for {name}")
    result = {}
    for key, target in table.items():
        row = sources[target["repository"]]
        aliases = target.get("anchors", {})
        findings = row["findings"].get(target["paper"], {})
        if any(aliases.get(e, e) not in findings for e in target["errata"]):
            raise ValueError(f"Unresolved transferred finding for {key}")
        result[key] = {k: target[k] for k in ("repository", "paper", "anchors", "archived", "providers") if k in target}
    return result


def transferred_page(key, target, depth):
    """Keep short URLs, language and deep links at every historic paper route."""
    params = f'repo={target["repository"]}&id={target["paper"]}'
    href = html.escape("../" * depth + "paper.html?" + params, quote=True)
    aliases = html.escape(json.dumps(target.get("anchors", {}), ensure_ascii=False), quote=True)
    providers = {}
    for fqn, (name, paper, anchor) in target.get("providers", {}).items():
        path = f"papers/{paper}/" if name == "Qatlib" else f"paper.html?repo={name}&id={paper}"
        providers[fqn] = "../" * depth + path + "#" + quote(anchor, safe="")
    providers = html.escape(json.dumps(providers, ensure_ascii=False), quote=True)
    return f'''<!doctype html><meta charset="utf-8">
<link rel="canonical" href="{href}">
<noscript><meta http-equiv="refresh" content="0;url={href}"></noscript>
<a href="{href}" data-anchors="{aliases}" data-providers="{providers}">{html.escape(key)}</a>
<script>
const link = document.querySelector('a');
const dest = new URL(link.href);
const aliases = JSON.parse(link.dataset.anchors);
const providers = JSON.parse(link.dataset.providers);
let anchor = location.hash.slice(1);
try {{ anchor = decodeURIComponent(anchor); }} catch {{}}
dest.hash = encodeURIComponent(Object.hasOwn(aliases, anchor) ? aliases[anchor] : anchor);
location.replace(Object.hasOwn(providers, anchor) ? providers[anchor] : dest.href);
</script>
'''


def redirect_page(destination: str) -> str:
    """Preserve filters and declaration anchors on local legacy aliases only."""
    uri = html.escape(destination, quote=True)
    refresh = f'<meta http-equiv="refresh" content="0;url={uri}">'
    link = f'<a href="{uri}">Open page</a>'
    start = '<!doctype html><meta charset="utf-8">'
    if destination.startswith("https://"):
        return start + refresh + link
    legacy = r"""
  const layer = /^#(?:layer=|Qatlib\/)(Foundations|Concepts|Papers)(?:\/([\w/]+))?$/.exec(dest.hash);
  if (layer) {
    if (layer[1] === 'Papers') {
      dest.pathname = dest.pathname.replace(/units\.html$/, 'papers.html');
      if (layer[2]) dest.searchParams.set('q',layer[2].split('/')[0]);
    } else {
      dest.searchParams.set('level',layer[1]);
      if (layer[2]) dest.searchParams.set('q',dest.hash.slice(1).replaceAll('/','.'));
    }
    dest.hash = '';
  }
""" if destination == "units.html" else ""
    # The destination is fixed by the generator. A query or fragment never supplies a URL.
    return start + "<noscript>" + refresh + "</noscript>" + link + """
<script>
const dest = new URL(document.querySelector('a').href);
if (dest.origin === location.origin) {
  dest.search = location.search;
  dest.hash = location.hash;""" + legacy + """
  location.replace(dest.href);
}
</script>
"""


def excluded_paper_notice(key, lang, modules, repo, revision, metadata_repo, metadata_revision):
    """Link retained code without reconstructing an excluded paper or assessing its claims."""
    zh = lang == "zh"
    reason = ("本版无法取得核对所需的原文，已从主库论文目录中排除此条目。本页不提供逐项结论或覆盖评价。"
              if zh else "The source edition needed for review is unavailable. This release excludes the "
              "record from the core paper catalogue and makes no claim about coverage.")
    manifest = f"https://github.com/{metadata_repo}/blob/{metadata_revision}/metadata/manifest.json"
    files = []
    for name in sorted(modules):
        if name.startswith(f"Qatlib.Papers.{key}."):
            path = quote(name.replace(".", "/") + ".lean")
            url = f"https://github.com/{repo}/blob/{revision}/{path}"
            files.append(f'<li id="module-{html.escape(name, quote=True)}"><a href="{html.escape(url, quote=True)}">'
                         f'<code>{html.escape(name)}</code></a></li>')
    sources = ""
    if files:
        title = "本版保留的 Lean 源码" if zh else "Lean source retained in this release"
        sources = f'<h2>{title}</h2><ul>{"".join(files)}</ul>'
    return f"""<main class="section"><article class="prose" style="overflow-wrap:anywhere">
<div class="prose-header"><h1>{key}</h1>
<code>Qatlib {revision[:10]}</code> ·
<a href="{html.escape(manifest, quote=True)}">{"查看元数据清单" if zh else "View the Metadata manifest"}</a></div>
<p>{reason}</p>
<p><a data-lookup="{key}" href="../../units.html?fqn=">{"按完整 Lean 名称查找定理" if zh else "Look up a theorem by its full Lean name"}</a>
 · <a href="../../papers.html">{"论文库" if zh else "Paper library"}</a></p>
{sources}</article></main>
<script>
(() => {{
  const lookup = document.querySelector('[data-lookup]');
  const href = lookup.href, label = lookup.textContent;
  function sync() {{
    for (const link of document.querySelectorAll('.lang-options a')) {{
      link.search = location.search;
      link.hash = location.hash;
    }}
    lookup.href = href;
    lookup.textContent = label;
    let name;
    try {{ name = decodeURIComponent(location.hash.slice(1)); }} catch {{ return; }}
    if (!name.startsWith('Qatlib.Papers.'+lookup.dataset.lookup+'.')) return;
    const dest = new URL(href);
    dest.searchParams.set('fqn',name);
    lookup.href = dest.href;
    lookup.append(' · ',name);
  }}
  window.addEventListener('hashchange',sync);
  sync();
}})();
</script>"""


def check_finding_keys(previous, current):
    """Require an explicit review of removals, including whole retired records."""
    for key, entries in previous.items():
        missing = entries.keys() - current.get(key, {}).keys()
        if missing:
            raise ValueError(f"Review missing errata for {key}: {sorted(missing)}")


def check_domain_lock(name, baseline, lake, lock, toolchain, pairing):
    """Reject new direct packages, transitive peers, and mismatched reference data."""
    rev = pairing["public_commit"]
    expected = "https://github.com/quantum-atlas-ai/qatlib.git"
    ref = baseline["reference_metadata"]
    if (baseline["qatlib"] != rev or ref["commit"] != pairing["metadata_commit"]
            or ref["repository"] != "quantum-atlas-ai/qatlib-metadata"
            or ref["tag"] != "v" + pairing["package"]["version"]
            or toolchain != baseline.get("lean", toolchain) or toolchain != pairing["lean_toolchain"]):
        raise ValueError("Domain baseline does not match the release pairing")
    required = lake["require"]
    direct = [p for p in lock["packages"] if not p["inherited"]]
    if (lake["name"] != name or lock["name"] != name or len(required) != 1 or len(direct) != 1
            or any(p["name"] != "Qatlib" or p["rev"] != rev for p in required + direct)
            or required[0]["git"] != expected or direct[0]["url"] != expected
            or any(p["name"].startswith("Qatlib") and p["inherited"] for p in lock["packages"])):
        raise ValueError("Expected an independent domain with only the locked Qatlib dependency")


def core_navigation(pairing: dict, read) -> dict:
    """Project only navigation from hash-checked, committed Metadata records."""
    def verified(path):
        raw = read(path)
        if hashlib.sha256(raw).hexdigest() != pairing["files"].get(path):
            raise ValueError(f"Paired Metadata hash mismatch: {path}")
        return raw

    owners = {}
    seen = set()
    for key, row in json.loads(verified("metadata/units.json")).items():
        path = f"metadata/units/{row['level']}/{key}.json"
        if (row["file"] != path or row["level"] not in ("Foundations", "Concepts")
                or not re.fullmatch(r"[A-Za-z0-9_]+", key)):
            raise ValueError(f"Invalid Unit path: {key}")
        unit = json.loads(verified(path))
        if unit["id"] != key or unit["level"] != row["level"]:
            raise ValueError(f"Unit identity mismatch: {key}")
        names = []
        for item in unit["modules"]:
            name = item["module"]
            if (name in seen or not name.startswith("Qatlib.")
                    or item["file"] != name.replace(".", "/") + ".lean"):
                raise ValueError(f"Invalid or duplicate Unit module: {name}")
            seen.add(name)
            names.append(name)
        owners[key] = sorted(names)
    _, entries = site.parse_references_text(verified("metadata/references.bib").decode())
    return {"units": owners, "references": len(entries)}


def refresh_source(name: str, checkout: Path, pairing: dict, registry=SOURCE_INDEX, *, tag=None, revision=None):
    """Offline maintenance only. Read committed JSON via Git, never the working copy."""
    import io
    import tarfile
    import tomllib

    sources = json.loads(registry.read_text())
    old = sources[name]
    core = name == "Qatlib"

    def git(*args):
        return subprocess.check_output(["git", "-C", str(checkout), *args])

    if core:
        rev = pairing["metadata_commit"]
    else:
        if not tag or not re.fullmatch(r"v[1-9][0-9]{3}\.(?:[1-9]|1[0-2])\.[1-9][0-9]*", tag):
            raise ValueError("Specify a stable vYYYY.M.N domain tag")
        rev = revision or git("rev-parse", f"refs/tags/{tag}^{{commit}}").decode().strip()
    if not re.fullmatch("[0-9a-f]{40}", rev):
        raise ValueError("Invalid immutable source revision")

    def read(path):
        return git("show", f"{rev}:{path}")

    def read_json(path):
        return json.loads(read(path))

    public = pairing["public_commit"]
    manifest = read_json("metadata/manifest.json")
    libs = {lib["namespace"]: lib for lib in manifest["libraries"]}
    code = libs[name]["commit"]
    if (manifest["schema_version"] != 4 or set(libs) - {name, "Qatlib"}
            or not re.fullmatch("[0-9a-f]{40}", code)
            or any(lib["lean_toolchain"] != pairing["lean_toolchain"]
                   or lib["repository"] != "quantum-atlas-ai/" + ("qatlib" if ns == "Qatlib" else ns)
                   for ns, lib in libs.items())
            or ("Qatlib" in libs and libs["Qatlib"]["commit"] != public)):
        raise ValueError("Inconsistent Metadata library manifest")
    row = {k: old[k] for k in ("en", "zh")}
    row.update(revision=rev, code=code, qatlib=public, reference=pairing["metadata_commit"],
               version="v" + pairing["package"]["version"], lean=pairing["lean_toolchain"])
    if not core:
        row["tag"] = tag
        check_domain_lock(name, read_json("workflow/baseline.json"),
                          tomllib.loads(read("lakefile.toml").decode()), read_json("lake-manifest.json"),
                          read("lean-toolchain").decode().strip(), pairing)
        if git("diff", "--name-only", code, rev, "--", name, name + ".lean", "lakefile.*", "lean-toolchain", "lake-manifest.json"):
            raise ValueError("Domain compilation inputs changed since its Metadata review")
        run = old.get("run")
        if run and run["head"] == rev:
            row["run"] = run

    paths = set(git("ls-tree", "-r", "--name-only", rev, "--", "metadata").decode().splitlines())
    findings = {}
    transfers = transfer_table()
    incoming = incoming_transfers(name, transfers)
    if core:
        classified = json.loads((site.SITE_ASSETS / "paper-classification.json").read_bytes())
        row["groups"] = {key: [] for key in ("zoo", "domain", "review")}
        archive = git("archive", rev, "metadata/units.json", "metadata/units", "metadata/references.bib")
        with tarfile.open(fileobj=io.BytesIO(archive)) as files:
            def member(path):
                entry = files.getmember(path)
                if not entry.isfile():
                    raise ValueError(f"Expected regular file: {path}")
                return files.extractfile(entry).read()
            # The refresh registry is temporary. Keep module names out of the paper asset.
            row["navigation"] = core_navigation(pairing, member)
    if paths == {"metadata/manifest.json"} and not core:
        row["count"] = 0
    else:
        papers = read_json("metadata/papers.json")
        catalog = read_json("metadata/reader/catalog.json")
        keys = set(papers)
        receiving = {target["paper"]: key for key, target in incoming.items()}
        verify_incoming = bool(receiving) and receiving.keys() <= keys
        current_coverage = {}
        if (catalog["schema_version"] != 4 or len(catalog["papers"]) != len(keys)
                or {item["id"] for item in catalog["papers"]} != keys
                or any({key for key in paths if key.startswith(prefix)} !=
                       {prefix + key + ".json" for key in keys}
                       for prefix in ("metadata/papers/", "metadata/reader/papers/"))):
            raise ValueError("Paper files and reader projections disagree")
        if not core and (not keys or not any(v.get("theorems", 0) for v in papers.values())):
            raise ValueError("A domain release needs at least one formalized paper")
        row["count"] = len(keys)
        row["indexes"] = {path: hashlib.sha256(read("metadata/" + path)).hexdigest()
                          for path in ("papers.json", "reader/catalog.json")}
        archive = git("archive", rev, "metadata/papers")
        with tarfile.open(fileobj=io.BytesIO(archive)) as records:
            seen = set()
            for member in records:
                if member.isdir():
                    continue
                if not member.isfile():
                    raise ValueError("Expected regular Paper files")
                raw = records.extractfile(member).read()
                if core and hashlib.sha256(raw).hexdigest() != pairing["files"][member.name]:
                    raise ValueError("Unpaired Paper file")
                paper = json.loads(raw)
                key = paper["id"]
                if key not in keys or member.name != f"metadata/papers/{key}.json":
                    raise ValueError("Paper identity mismatch")
                seen.add(key)
                if verify_incoming and key in receiving:
                    old_id = receiving[key]
                    check_received(old_id, incoming[old_id], paper)
                    if incoming[old_id].get("providers"):
                        current_coverage[old_id] = paper["coverage_claims"]
                if core:
                    group, digest = classified.get(key, ("review", None))
                    category = group if digest == paper["source"]["sha256"] else "review"
                    row["groups"][category].append(key)
                entries = {e["id"]: e["assessment"]["status"] for e in paper["errata"]}
                if len(entries) != len(paper["errata"]) or set(entries.values()) - ASSESSMENTS:
                    raise ValueError(f"Invalid errata in {key}")
                if entries:
                    findings[key] = entries
            if seen != keys:
                raise ValueError("Incomplete Paper archive")
        if verify_incoming:
            base = "workflow/qatlib-transfer/v2026.12.10/papers/"
            archive = git("archive", rev, base)
            with tarfile.open(fileobj=io.BytesIO(archive)) as files:
                for key, target in incoming.items():
                    path = f"{base}{key}.json"
                    entry = files.getmember(path)
                    raw = files.extractfile(entry).read() if entry.isfile() else None
                    if not raw or hashlib.sha256(raw).hexdigest() != target["archive_sha256"]:
                        raise ValueError(f"Missing original record for {key}")
                    if key in current_coverage:
                        evidence = external_coverage(json.loads(raw), current_coverage[key], target["providers"])
                        if evidence:
                            row.setdefault("external_coverage", {})[key] = evidence
            row["transfer_receipt"] = transfer_receipt(row, incoming)
    previous = dict(old.get("findings") or {})
    if core:
        # Only a recorded handover or explicit manifest exclusion may relinquish
        # a finding. Destination tags are checked together in resolve_transfers
        # before publication.
        for key in transfers.keys() - keys:
            if not set(previous.get(key, {})) - set(transfers[key]["errata"]):
                previous.pop(key, None)
        for key in set(manifest.get("excluded_papers", {})) - keys:
            previous.pop(key, None)
        for ids in row["groups"].values():
            ids.sort()
    check_finding_keys(previous, findings)
    row["findings"] = dict(sorted(findings.items()))
    sources[name] = row
    registry.write_text(json.dumps(sources, ensure_ascii=False, indent=2) + "\n")
    return name, rev, row["count"], len(findings)


def attach_retained_modules(routes, transfers):
    """Some compatibility imports have no declarations to index in the receiving library."""
    if not transfers:
        return
    if routes.keys() != transfers.keys():
        raise ValueError("Portal routes and paired transfer inventory differ")
    for key, record in transfers.items():
        route = routes[key]
        if (record["repository"] != "quantum-atlas-ai/" + route["repository"]
                or record["paper"] != route["paper"]):
            raise ValueError(f"Incorrect paired destination for {key}")
        modules = sorted(record["retained_modules"])
        for module in modules:
            if not re.fullmatch(r"Qatlib\.Papers\." + re.escape(key) + r"(?:\.[A-Za-z0-9_]+)+", module):
                raise ValueError(f"Unexpected retained module for {key}")
        if modules:
            route["retained"] = modules


def publish_sources(pairing, count, assets, papers=None, transfers=None, excluded=None):
    """Version navigation alongside the portal. A new core pair never inherits stale findings."""
    sources = json.loads(SOURCE_INDEX.read_text())
    core = sources["Qatlib"]
    core.pop("navigation", None)
    core.pop("excluded", None)
    if core["revision"] != pairing["metadata_commit"]:
        core.pop("groups", None)
        core.update(revision=pairing["metadata_commit"], code=pairing["public_commit"],
                    qatlib=pairing["public_commit"], reference=pairing["metadata_commit"],
                    version=("v" + pairing["package"]["version"] if "package" in pairing else pairing["public_commit"][:8]),
                    lean=pairing.get("lean_toolchain", ""),
                    count=count, findings=None,
                    indexes={k: pairing["files"]["metadata/" + k] for k in ("papers.json", "reader/catalog.json")})
    if (core["code"] != pairing["public_commit"] or core["count"] != count
            or any(pairing["files"]["metadata/" + k] != v for k, v in core["indexes"].items())):
        raise ValueError("Paper navigation and release pairing disagree")
    for name, row in sources.items():
        if (not re.fullmatch("Qatlib[A-Za-z]*", name)
                or any(not re.fullmatch("[0-9a-f]{40}", row[k])
                       for k in ("revision", "code", "qatlib", "reference"))):
            raise ValueError("Invalid paper source")
    if papers is not None:
        routes = resolve_transfers(sources, papers, transfer_table())
        attach_retained_modules(routes, transfers)
        if routes:
            core["transfers"] = routes
        else:
            core.pop("transfers", None)
        if excluded:
            for key, reason in excluded.items():
                if (not re.fullmatch("[A-Za-z][A-Za-z0-9_]*", key) or reason != "source_unavailable"
                        or key in papers or key in routes):
                    raise ValueError(f"Invalid or conflicting paper exclusion: {key}")
            core["excluded"] = sorted(excluded)
    raw = json.dumps(sources, ensure_ascii=False, separators=(",", ":")).encode()
    filename = "paper-sources-" + hashlib.sha256(raw).hexdigest()[:16] + ".json"
    (assets / filename).write_bytes(raw)
    return "assets/" + filename


def publish_module_routes(pairing, units, modules, assets, local=None):
    """Emit a lazy, versioned module-to-Unit index, without statements or reader payloads."""
    if local and (local / "units").is_dir():
        navigation = core_navigation(pairing, lambda path: (local / path.removeprefix("metadata/")).read_bytes())
    else:
        core = json.loads(SOURCE_INDEX.read_bytes())["Qatlib"]
        if (core["revision"], core["code"]) != (pairing["metadata_commit"], pairing["public_commit"]):
            return None, None
        navigation = core.get("navigation")
    if navigation is None:
        # Index-only rehearsals can still use the topic tree and theorem lookup.
        return None, None
    owners = navigation["units"]
    if owners.keys() != units.keys():
        raise ValueError("Inconsistent Unit navigation")
    for names in owners.values():
        if not modules.issuperset(names):
            raise ValueError("Unknown Lean module in Unit navigation")
    payload = {"code": pairing["public_commit"], "metadata": pairing["metadata_commit"], "units": owners}
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()
    digest = hashlib.sha256(raw).hexdigest()
    (assets / f"unit-modules-{digest[:16]}.json").write_bytes(raw)
    return digest, navigation["references"]


def read_pinned_bytes(url: str, limit: int | None = None) -> bytes:
    """Retry temporary Raw failures at the same immutable path, bypassing cached 5xxs."""
    for attempt in range(3):
        try:
            target = url if not attempt else f"{url}?attempt={attempt + 1}"
            with urlopen(target, timeout=30) as response:
                return response.read(limit) if limit is not None else response.read()
        except OSError as error:
            if isinstance(error, HTTPError):
                error.close()
                if error.code not in (500, 502, 503, 504):
                    raise
            if attempt == 2:
                raise
            time.sleep(1 + attempt)


def read_pinned_indexes(receipt: dict, metadata_base: str, local: Path | None = None):
    if not all(re.fullmatch(r"[0-9a-f]{40}", receipt.get(key,"")) for key in ("metadata_commit","public_commit")):
        raise ValueError("Invalid exact release pairing")
    names = ("manifest.json", "papers.json", "units.json", "theorems.json")
    def read(name):
        raw = (local / name).read_bytes() if local else read_pinned_bytes(metadata_base + name)
        if hashlib.sha256(raw).hexdigest() != receipt["files"]["metadata/"+name]:
            raise ValueError(f"Paired Metadata index hash mismatch: {name}")
        return name, json.loads(raw)
    with ThreadPoolExecutor(max_workers=4) as pool:
        result = dict(pool.map(read, names))
    manifest = result["manifest.json"]
    if manifest["schema_version"] != 4 or not any(x["namespace"]=="Qatlib" and x["commit"]==receipt["public_commit"] for x in manifest["libraries"]):
        raise ValueError("Metadata is paired with another Qatlib release")
    return result


def source_inventory(repo: Path, revision: str, modules: set[str] | None = None) -> dict:
    """Read only the Git tree path inventory, never parse Lean source or run Lake."""
    paths = subprocess.check_output(["git","-C",str(repo),"ls-tree","-rz","--name-only",revision,"--","Qatlib"])
    sizes = Counter()
    directories = defaultdict(set)
    for path in paths.decode().split("\0"):
        parts = path.split("/")
        if len(parts) < 3 or not path.endswith(".lean") or parts[1] not in site.PANEL_LAYERS:
            continue
        layer = parts[1]
        if modules is not None:
            modules.add(path.removesuffix(".lean").replace("/", "."))
        sizes[layer] += 1
        if len(parts) > 3:
            directories[layer].add(parts[2])
    layers = {layer: {"module_count": sizes[layer], "dir_count": len(directories[layer])}
              for layer in site.PANEL_LAYERS}
    return {"layers": layers, "total_modules": sum(sizes.values()),
            "total_dirs": sum(len(directories[layer]) for layer in site.PANEL_LAYERS)}


def home_branches(units, sources, lang):
    """Link into the same topic filters and immutable sources as the two live readers."""
    def leaf(path, title, count, version=""):
        tag = f'<small>{html.escape(version)}</small>' if version else ""
        return (f'<a href="{html.escape(path, quote=True)}"><span>{html.escape(title)}</span>'
                f'{tag}<b>{count:,}</b></a>')

    def branch(label, count, entries):
        return (f'<details><summary>{html.escape(label)}<b>{count:,}</b></summary>'
                f'<div>{"".join(entries)}</div></details>')

    def navigation(title, number, contents):
        return (f'<nav class="qt-branches" aria-label="{title}">'
                f'<div class="qt-caption"><span>{title}</span><span>{number}</span></div>{contents}</nav>')

    result = {}
    for layer in ("Foundations", "Concepts"):
        counts = Counter(row["topic"] for row in units.values() if row["level"] == layer and row.get("topic"))
        families = defaultdict(list)
        for topic, count in sorted(counts.items()):
            first, _, rest = topic.partition(".")
            path = f"units.html?level={layer}&topic={quote(topic, safe='')}"
            families[first].append((count, leaf(path, rest or first, count)))
        contents = "".join(branch(label, sum(n for n, _ in items), (row for _, row in items))
                           for label, items in families.items())
        result[layer.lower()] = navigation("主题" if lang == "zh" else "Topic",
                                           "单元数" if lang == "zh" else "Units", contents)
    links = (leaf("papers.html?repo="+quote(name, safe=""), row[lang], row["count"],
                  row.get("tag") or (row["version"] if name == "Qatlib" else ""))
             for name, row in sources.items())
    result["papers"] = navigation("来源" if lang == "zh" else "Library",
                                  "论文数" if lang == "zh" else "Records", "".join(links))
    return result


def live_kpi_panel(tree: dict, papers: dict, units: dict, theorem_count: int, lang: str) -> str:
    """Retain the homepage table styling with exact path/Metadata counts."""
    zh = lang == "zh"
    headers = ("层级", "Lean 模块", "物理目录", "Metadata 记录") if zh else ("Layer", "Lean modules", "Physical directories", "Metadata records")
    rows = []
    unit_counts = Counter(row["level"] for row in units.values())
    for layer in site.PANEL_LAYERS:
        row = tree["layers"][layer]
        count = len(papers) if layer == "Papers" else unit_counts[layer]
        rows.append(f"<tr><th>{layer}</th><td>{row['module_count']:,}</td><td>{row['dir_count']:,}</td><td>{count:,}</td></tr>")
    title = "可复用研究成果" if zh else "Reusable research results"
    detail = (f"已索引 {theorem_count:,} 条真实定理。论文和 Unit 记录从固定 Metadata 版本读取。"
              if zh else f"{theorem_count:,} indexed public theorems. Paper and Unit records use the pinned Metadata release.")
    return ('<section class="section panel-kpi-section"><div class="section-header"><h2>'+title+'</h2><p>'+detail+'</p></div>'
            '<div class="panel-table-wrap"><table class="panel-table"><thead><tr>'+''.join(f'<th>{x}</th>' for x in headers)
            +'</tr></thead><tbody>'+''.join(rows)+'</tbody></table></div></section>')


def verify_portal_routes(output: Path) -> list[str]:
    """Check every generated internal link against the complete in-memory path set."""
    files = set()
    for p in output.rglob("*"):
        if p.is_symlink():
            raise ValueError(f"Unexpected symlink in generated portal: {p}")
        if p.is_file():
            files.add(p.relative_to(output).as_posix())
    errors = []
    for name in sorted(f for f in files if f.endswith(".html")):
        parent = posixpath.dirname(name)
        parser = site._LinkCollector()
        parser.feed((output/name).read_text(encoding="utf-8"))
        for raw in parser.links:
            if raw.startswith(("http://","https://","mailto:","javascript:","data:","#","//")):
                continue
            clean = unquote(raw.split("#",1)[0].split("?",1)[0])
            if not clean:
                continue
            target = posixpath.normpath(posixpath.join(parent,clean))
            if target.startswith(("../","/")) or (target not in files and posixpath.join(target,"index.html") not in files):
                if target == "." and "index.html" in files:
                    continue
                errors.append(f"{name} -> broken link: {raw}")
    return errors


def rewrite_docgen_links(text: str, *, prefix: str, locale: str, repository: str, revision: str,
                         portal_revision: str, metadata_repository: str, metadata_revision: str) -> str:
    """Keep legacy portal styling but replace generated API destinations with source links."""
    source=f"https://github.com/{repository}"
    bibliography=f"https://github.com/{metadata_repository}/blob/{metadata_revision}/metadata/references.bib"
    site_prefix=prefix+locale
    def rewrite(match):
        attr, value=match.groups()
        route=html.unescape(value)
        repo_link = re.fullmatch(re.escape(source) + r"/(blob|tree)/main/([^#?]+)(.*)", route)
        if repo_link:
            kind, path, suffix = repo_link.groups()
            pin = portal_revision if is_portal_path(path) else revision
            dest = bibliography if path == "docs/references.bib" else f"{source}/{kind}/{pin}/{path}"
            return f'{attr}="{html.escape(dest + suffix, quote=True)}"'
        m=re.fullmatch(r"(?:\./|\.\./)*docs/(.*)", route)
        if m:
            target=m.group(1).split("#",1)[0].split("?",1)[0]
            if target=="search.html":
                dest=site_prefix+"papers.html"
            elif target=="Qatlib.html":
                dest=f"{source}/blob/{revision}/Qatlib.lean"
            elif target=="references.html":
                dest=bibliography
            elif target.startswith("Qatlib/") and target.endswith(".html") and not target.endswith("/index.html"):
                dest=f"{source}/blob/{revision}/{target[:-5]}.lean"
            elif target.startswith("Qatlib/"):
                dest=f"{source}/tree/{revision}/{target.removesuffix('index.html').rstrip('/')}"
            else:
                dest=f"{source}/tree/{revision}/Qatlib"
            return f'{attr}="{html.escape(dest,quote=True)}"'
        if re.fullmatch(r"(?:\./|\.\./)*(?:en/)?(?:dependencies\.html(?:#.*)?|modules\.html)",route):
            return f'{attr}="{site_prefix}units.html"'
        layer = re.fullmatch(r"(?:\./|\.\./)*(?:en/)?modules\.html#layer=(Foundations|Concepts|Papers)",route)
        if layer:
            target = "papers.html" if layer[1] == "Papers" else "units.html?level="+layer[1]
            return f'{attr}="{site_prefix+target}"'
        directory = re.fullmatch(r"(?:\./|\.\./)*(?:en/)?modules\.html#Qatlib/(Foundations|Concepts|Papers)/(.+)",route)
        if directory:
            if directory[1] == "Papers":
                target = "papers.html?q=" + quote(directory[2].split("/")[0], safe="")
            else:
                query = f"Qatlib/{directory[1]}/{directory[2]}".rstrip("/").replace("/", ".")
                target = "units.html?q=" + quote(query, safe="")
            return f'{attr}="{site_prefix+target}"'
        return match.group(0)
    text=re.sub(r'(href|action)="([^"]+)"',rewrite,text)
    zh = not locale
    source_label = "Lean 源码" if zh else "Lean source"
    text=re.sub(r'(<a [^>]*class="nav-api-btn"[^>]*>).*?(</a>)',lambda m:m[1]+source_label+m[2],text,flags=re.S)
    text=text.replace("API ↗",source_label+" ↗")
    labels=site.strings_for("zh" if zh else "en")
    replace_labels={
        labels["home"]["cta_api"]:source_label,
        labels["home"]["cta_mods"]:"模块树" if zh else "Module tree",
        labels["ui"]["nav_api"]:source_label,
        labels["ui"]["footer_api"]:source_label,
        labels["ui"]["api_group_heading"]:"源码与书目" if zh else "Source & bibliography",
        labels["ui"]["nav_graph"]:"Unit" if zh else "Units",
        labels["ui"]["search_placeholder"]:"搜索论文…" if zh else "Search papers…",
    }
    new_api_links=("源码目录 ↗","Qatlib 总入口 ↗","参考书目 ↗","源码仓库 ↗") if zh else ("Source tree ↗","Qatlib umbrella ↗","Bibliography ↗","Source repository ↗")
    replace_labels.update(zip(labels["ui"]["api_links"],new_api_links))
    replace_labels[labels["ui"]["footer_refs"]] = "参考书目" if zh else "Bibliography"
    for old,new in replace_labels.items():
        text=text.replace(html.escape(old),html.escape(new))
    return text


def reader_placeholder(lang: str, attributes: dict[str, str]) -> str:
    """Leave the skip target and its focus behavior to the shared page shell."""
    loading, notice, label = (
        ("正在读取本版元数据…", "在线阅读器需要 JavaScript。", "查看本版元数据")
        if lang == "zh" else
        ("Loading pinned Metadata…", "This reader requires JavaScript. ", "View Metadata")
    )
    repository = attributes["data-metadata-repository"]
    revision = attributes["data-core-metadata"]
    source = html.escape(f"https://github.com/{repository}/tree/{revision}/metadata", quote=True)
    fields = " ".join(f'{k}="{html.escape(v, quote=True)}"' for k, v in attributes.items())
    return (
        f'<main class="metadata-reader" {fields}>'
        f'<p role="status">{loading}</p>'
        f'<noscript>{notice}<a href="{source}">{label}</a></noscript></main>'
    )


def build(repo: Path, output: Path, pairing: dict, metadata_repository: str,
          metadata_dir: Path | None=None, metadata_base: str | None=None, check=True):
    revision=pairing["public_commit"]
    portal_revision = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()
    if revision not in eligible_revisions(repo, portal_revision):
        raise ValueError("Metadata pairing is not for the portal revision or a portal-only ancestor")
    metadata_tag=pairing.get("metadata_tag","qatlib-"+revision)
    source_repository="quantum-atlas-ai/qatlib"
    base=metadata_base or f"https://raw.githubusercontent.com/{metadata_repository}/{pairing['metadata_commit']}/metadata/"
    if not base.endswith("/"):raise ValueError("Metadata base must end in /")
    index=read_pinned_indexes(pairing,base,metadata_dir)
    papers,units=index["papers.json"],index["units.json"]
    theorem_count=index["theorems.json"].get("count",len(index["theorems.json"]))
    if output.exists():raise FileExistsError(f"Expected new output directory: {output}")
    assets=output/"assets";assets.mkdir(parents=True)
    math_script = "katex-0.19.2.min.js"
    shutil.copy2(site.SITE_ASSETS / "vendor" / math_script, assets / math_script)
    manifest = index["manifest.json"]
    navigation = publish_sources(pairing, len(papers), assets, papers, manifest.get("domain_transfers"),
                                 manifest.get("excluded_papers"))
    published = json.loads((output/navigation).read_text(encoding="utf-8"))
    transfers = published["Qatlib"].get("transfers", {})
    excluded = published["Qatlib"].get("excluded", [])
    (output/".nojekyll").write_text("")
    for name,data in (("style.css",site.SITE_CSS),("theme-init.js",site.THEME_INIT_JS),("site.js",site.SITE_JS)):
        (assets/name).write_text(data,encoding="utf-8")
    for name in ("i18n.js","research-tree.css","metadata-reader.css","metadata-live-reader.js","object-browser.js","paper-library.js","paper-library.css"):
        shutil.copy2(site.SITE_ASSETS/name, assets/name)
    for name in ("qatlib-wordmark.svg","qatlib-wordmark.png","qatlib-wordmark-dark.svg",site.SOCIAL_IMAGE):
        path=repo/site.BRAND_ASSETS/name
        shutil.copy2(path if path.is_file() else site.FAVICON_ASSETS.parent/name,assets/name)
    for p in site.FAVICON_ASSETS.iterdir():
        if p.suffix in (".png",".ico") or p.name==site.ADAPTIVE_FAVICON:shutil.copy2(p,output/p.name)

    site.package_intake(repo,output,portal_revision)
    toolchain=site.read_lean_toolchain(repo)
    tag=toolchain.split(":")[-1]
    modules = set()
    tree=source_inventory(repo,revision,modules)
    module_digest, bib_count = publish_module_routes(pairing, units, modules, assets, metadata_dir)
    # The source-only landing page has the same overview, typography and navigation.
    # Do not build an API, dependency graph, embedded reader data or huge detail views.
    old_nav=dict(site.NAV_PAGES)
    site.NAV_PAGES.pop(site.DEPENDENCY_GRAPH_PAGE,None)
    site.NAV_PAGES["units.html"]="nav_modules"
    site.NAV_PAGES.pop("modules.html",None)

    object_source = site.SITE_ASSETS / "object-source.json"
    companion = json.loads(object_source.read_bytes()) if object_source.is_file() else {}
    has_objects = (companion.get("code") == revision and companion.get("metadata") == pairing["metadata_commit"])
    if has_objects and not (re.fullmatch(r"[0-9a-f]{40}", companion["revision"]) and
                            re.fullmatch(r"[0-9a-f]{64}", companion["sha256"])):
        raise ValueError("Invalid object companion pin")

    def page(lang,relative,title,body,live_kind=None,ident=""):
        locale=site.LOCALES[lang]["prefix"]
        target=output/locale/relative;target.parent.mkdir(parents=True,exist_ok=True)
        pref=site.root_relative(locale+relative)
        if live_kind:
            attrs={"data-live-reader":live_kind,"data-reader-id":ident,
                   "data-metadata-base":base,"data-locale-root":pref+locale or "./",
                   "data-core-metadata":pairing["metadata_commit"],"data-metadata-repository":metadata_repository,
                   "data-public-commit":revision,"data-source-base":f"https://github.com/{source_repository}/blob/{revision}/"}
            if live_kind in ("papers", "paper", "domain-paper") or (live_kind == "unit" and transfers):
                attrs["data-paper-sources"] = pref + navigation
            if has_objects and live_kind in ("unit", "units", "paper"):
                attrs.update({"data-object-commit": companion["revision"],
                              "data-object-digest": companion["sha256"]})
            if live_kind == "units":
                attrs["data-theorem-digest"] = pairing["files"]["metadata/theorems.json"]
                attrs["data-release-tag"] = metadata_tag
                if module_digest:
                    attrs["data-module-routes"] = f"{pref}assets/unit-modules-{module_digest[:16]}.json"
                    attrs["data-module-digest"] = module_digest
            body=reader_placeholder(lang, attrs)
        doc=site.render_page_shell(title=title,lang=lang,page_slug=relative,root_prefix=pref,toolchain_tag=tag,wordmark_nav=site.render_wordmark(pref,"nav-wordmark"),body_html=body)
        doc=rewrite_docgen_links(doc,prefix=pref,locale=locale,repository=source_repository,revision=revision,
                                 portal_revision=portal_revision,metadata_repository=metadata_repository,
                                 metadata_revision=pairing["metadata_commit"])
        if live_kind:
            doc=doc.replace("</head>",f'<link rel="stylesheet" href="{pref}assets/metadata-reader.css"></head>').replace("</body>",f'<script src="{pref}assets/metadata-live-reader.js" defer></script></body>')
        if live_kind in ("papers", "paper", "domain-paper") or (live_kind == "unit" and transfers):
            doc = doc.replace("</head>", f'<link rel="stylesheet" href="{pref}assets/paper-library.css"></head>')
            marker = f'<script src="{pref}assets/metadata-live-reader.js"'
            doc = doc.replace(marker, f'<script src="{pref}assets/paper-library.js" defer></script>' + marker)
        if live_kind in ("paper", "domain-paper"):
            marker = f'<script src="{pref}assets/metadata-live-reader.js"'
            doc = doc.replace(marker, f'<script src="{pref}assets/{math_script}" defer></script>' + marker)
        if has_objects and live_kind in ("unit", "units", "paper"):
            marker = f'<script src="{pref}assets/metadata-live-reader.js"'
            doc = doc.replace(marker, f'<script src="{pref}assets/object-browser.js" defer></script>' + marker)
        if live_kind or relative == "index.html":
            doc = doc.replace("</head>", f'<link rel="stylesheet" href="{pref}assets/research-tree.css"></head>')
        target.write_text(doc,encoding="utf-8")

    def redirect(target: Path, destination: str):
        target.parent.mkdir(parents=True,exist_ok=True)
        target.write_text(redirect_page(destination), encoding="utf-8")

    try:
        for lang,info in site.LOCALES.items():
            loc=info["prefix"];suffix=info["md_suffix"];readme=repo/f"README{suffix}.md"
            areas,bibtex=site.parse_readme_areas_and_bibtex(readme)
            pref=site.root_relative(loc+"index.html")
            home=site.build_home_body(lang=lang,root_prefix=pref,toolchain_tag=tag,wordmark_hero=site.render_wordmark(pref,"hero-wordmark"),tree_stats=tree,bib_count=bib_count,areas=areas,bibtex_str=bibtex,kpi_html=live_kpi_panel(tree,papers,units,theorem_count,lang), theorem_count=theorem_count, release_revision=revision, branches=home_branches(units,published,lang))
            page(lang,"index.html","Qatlib",home)
            for slug,source_file in (("getting-started.html",f"docs/getting-started{suffix}.md"),("architecture.html",f"docs/architecture{suffix}.md"),("contributing.html",f"CONTRIBUTING{suffix}.md"),("changelog.html","CHANGELOG.md")):
                title,prose,toc=site.process_markdown_guide(repo/source_file,repo,lang,pref)
                if slug=="architecture.html":
                    scripts=repo/f"scripts/README{suffix}.md"
                    if scripts.is_file():
                        _,extra,_=site.process_markdown_guide(scripts,repo,lang,pref)
                        prose+='<h2 id="tooling">Tooling</h2>'+extra
                body=site.build_docs_layout(page_title=title,source_rel=source_file,lang=lang,page_slug=slug,root_prefix=pref,prose_html=prose,toc=toc)
                page(lang,slug,title,body)
            page(lang,"papers.html","论文库" if lang=="zh" else "Paper library","",live_kind="papers")
            page(lang,"paper.html","领域论文" if lang=="zh" else "Domain paper","",live_kind="domain-paper")
            page(lang,"units.html","模块树" if lang=="zh" else "Module tree","",live_kind="units")
            redirect(output/loc/"modules.html","units.html")
            redirect(output/loc/"dependencies.html","units.html")
            for key,row in sorted(papers.items()):
                page(lang,f"papers/{key}/index.html","Paper · "+row["title"],"",live_kind="paper",ident=key)
                redirect(output/loc/f"papers/{key}.html",key+"/")
            for key in excluded:
                notice = excluded_paper_notice(key, lang, modules, source_repository, revision,
                                                metadata_repository, pairing["metadata_commit"])
                page(lang, f"papers/{key}/index.html", key, notice)
                redirect(output/loc/f"papers/{key}.html", key+"/")
            for key, destination in sorted(transfers.items()):
                for name, depth in ((key+"/index.html", 2), (key+".html", 1)):
                    alias = output / loc / "papers" / name
                    alias.parent.mkdir(parents=True, exist_ok=True)
                    alias.write_text(transferred_page(key, destination, depth), encoding="utf-8")
            for key,row in sorted(units.items()):
                level=row["level"]
                page(lang,f"units/{level}/{key}/index.html","Unit · "+row["title"],"",live_kind="unit",ident=key)
                redirect(output/loc/f"units/{key}.html",level+"/"+key+"/")
    finally:
        site.NAV_PAGES.clear();site.NAV_PAGES.update(old_nav)

    # Old locale aliases and API root preserve useful routes without publishing DocGen.
    for p in (output/"en").rglob("*.html"):
        rel=p.relative_to(output/"en");alias=output/"zh"/rel
        old = rel.parts[1].removesuffix(".html") if rel.parts[0]=="papers" else ""
        if old in transfers:
            alias.parent.mkdir(parents=True, exist_ok=True)
            alias.write_text(transferred_page(old, transfers[old], len(rel.parts)), encoding="utf-8")
        else:
            redirect(alias, "../"*len(rel.parts)+rel.as_posix())
    redirect(output/"docs/index.html",f"https://github.com/{source_repository}/tree/{revision}/Qatlib")
    # A legacy deep API URL falls back to the corresponding source file, not a missing DocGen page.
    (output/"404.html").write_text(r'''<!doctype html><meta charset="utf-8"><title>Qatlib</title><p>Page moved. <a href="./">Open Qatlib</a>.</p><script>const m=location.pathname.match(/\/docs\/(Qatlib\/.*?)\.html$/);if(m)location.replace('''+json.dumps(f"https://github.com/{source_repository}/blob/{revision}/")+'''+m[1]+'.lean');</script>''')
    pages=sorted(output.rglob("*.html"))
    digest=hashlib.sha256()
    for p in pages:digest.update(p.relative_to(output).as_posix().encode()+b"\0"+hashlib.sha256(p.read_bytes()).digest())
    release={"revision":revision,"portal_revision":portal_revision,"toolchain":toolchain,"metadata":{"tag":metadata_tag,"revision":pairing["metadata_commit"],"sha256":pairing["tree_sha256"],"base":base},"metadataV4":{"papers":len(papers),"units":len(units),"theorems":theorem_count},"readerHtml":{"pages":len(pages),"sha256":digest.hexdigest()},"mode":"live-metadata","api":None}
    release["paperSources"] = navigation
    release["paperTransfers"] = len(transfers)
    (output/"site-release.json").write_text(json.dumps(release,indent=2)+"\n")
    if check:
        for lang,info in site.LOCALES.items():
            root=output/info["prefix"]
            assert {p.parent.name for p in (root/"papers").glob("*/index.html")}==set(papers) | set(transfers) | set(excluded)
            assert {p.parent.name for p in (root/"units").glob("*/*/index.html")}==set(units)
        assert not (output/"metadata-v4").exists()
        assert len(list((output/"docs").rglob("*.html")))==1
        errors=verify_portal_routes(output)
        if errors:raise ValueError("Portal link verification failed: "+"; ".join(errors[:20]))
    return release


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo-root",type=Path,default=Path("."))
    p.add_argument("--out-dir",type=Path)
    p.add_argument("--refresh-source", help="Refresh one registered library from a local Git checkout")
    p.add_argument("--tag", help="Stable domain tag for offline refresh")
    p.add_argument("--checkout", type=Path, help="Metadata or domain checkout for offline refresh")
    p.add_argument("--pairing",type=Path,required=True)
    p.add_argument("--metadata-repository",default="quantum-atlas-ai/qatlib-metadata")
    p.add_argument("--metadata-dir",type=Path,help="Local verified indexes for rehearsal")
    p.add_argument("--metadata-base",help="Browser test/rehearsal override; production uses the pinned raw GitHub URL")
    args=p.parse_args()
    if args.refresh_source:
        if not args.checkout:
            p.error("--refresh-source requires --checkout")
        print(refresh_source(args.refresh_source, args.checkout, json.loads(args.pairing.read_text()), tag=args.tag))
        return
    if not args.out_dir:
        p.error("--out-dir is required to build the portal")
    started=time.perf_counter()
    print(json.dumps(build(args.repo_root.resolve(),args.out_dir.resolve(),json.loads(args.pairing.read_text()),args.metadata_repository,args.metadata_dir,args.metadata_base)))
    print(f"Lightweight portal built and verified in {time.perf_counter()-started:.2f} seconds.",file=__import__("sys").stderr)
if __name__=="__main__":main()
