#!/usr/bin/env python3
"""Stage 1 Staging fast-export, 5-field Call Card generator, and hygiene-aware retrieval.

Builds a fast local Call Card index combining the released qatlib-metadata object-index
with live incremental overlays from the current qatlib-staging worktree (and optional
domain concept trees). Every search hit renders a structured 5-field Call Card:
  1. FQN + exact `import` module & line
  2. Full explicit Lean type signature (untruncated)
  3. Detected carrier/norm/convention tags + docstring summary
  4. Exact transitive import weight (Qatlib Q, Mathlib M, Physlib/QuantumInfo P)
  5. Hygiene badges (thin-leaf, heavy-imports, opaque-bundle, paper-ns-leak)
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import gzip
import json
import math
from pathlib import Path
import re
import sqlite3
import subprocess
import sys
import time

IMP_RE = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(\S+)", re.M)
BUNDLE_NAME_RE = re.compile(
    r"^(?:g\d+p?|clause\d+|part\d+_clause\d+|theorem\d+|lemma\d+|prop\d+|cor\d+)(?:_|$)|_consumer$",
    re.I,
)
DECL_HEAD_RE = re.compile(
    r"^(?:(?:@\[[^\]]+\]\s*)*(?:noncomputable\s+|protected\s+|private\s+|unsafe\s+)*)"
    r"(theorem|lemma|def|abbrev|structure|class|inductive)\s+([A-Za-z_][A-Za-z0-9_'.]*)",
)
NS_RE = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_.]*)\s*$")
END_NS_RE = re.compile(r"^\s*end(?:\s+([A-Za-z_][A-Za-z0-9_.]*))?\s*$")

STOPWORDS = {
    "a", "an", "and", "are", "as", "at", "be", "by", "can", "do", "for", "from",
    "get", "how", "if", "in", "into", "is", "it", "its", "of", "on", "or", "our",
    "show", "so", "that", "the", "their", "this", "to", "use", "using", "we",
    "what", "when", "which", "while", "with", "without",
}

# General quantum-mathematics synonym clusters (domain-general, not target-hardcoded).
SYNONYM_GROUPS: tuple[tuple[str, ...], ...] = (
    ("twirl", "twirling", "conjugation", "conj", "average"),
    ("dephasing", "dephase", "diagonal"),
    ("dilation", "fromblocks", "hermitiandilation"),
    ("commutant", "centralizer", "scalar"),
    ("separable", "isseparablestate", "isseparablemixed", "product", "ppt"),
    ("partialtranspose", "transpose", "ppt"),
    ("partialtrace", "discard", "marginal", "trace"),
    ("fidelity", "overlap", "jamiolkowski"),
    ("depolarizing", "depolarize", "maximallymixed"),
    ("frobenius", "hilbertschmidt", "hs", "tracenorm"),
    ("locc", "loccprotocol", "loccchannel", "locccomplete"),
    ("bloch", "pauli", "possemidef"),
    ("euler", "rotation", "hadamard"),
    ("kraus", "channel", "cptp", "povm"),
    ("krawtchouk", "char", "parity", "hamming"),
    ("derivative", "shift", "harmonic"),
)

SYNONYM_MAP: dict[str, list[str]] = defaultdict(list)
for _grp in SYNONYM_GROUPS:
    for _tok in _grp:
        SYNONYM_MAP[_tok].extend(t for t in _grp if t != _tok)


def tokenize(text: str) -> set[str]:
    spaced = re.sub(r"([a-z0-9])([A-Z])", r"\1 \2", text)
    spaced = re.sub(r"([A-Z])([A-Z][a-z])", r"\1 \2", spaced)
    return {
        t
        for t in re.findall(r"[a-z0-9]+", spaced.lower())
        if len(t) > 1 and t not in STOPWORDS
    }


def detect_carriers(sig: str, module: str = "") -> list[str]:
    tags: list[str] = []
    if re.search(r"Matrix\s*\(\s*Fin\s+2\s*\)\s*\(\s*Fin\s+2\s*\)|Operator\s+2\b", sig):
        tags.append("Fin 2")
    if re.search(r"Matrix\s+Bool\s+Bool|\bBool\b\s*→\s*ℂ", sig):
        tags.append("Bool")
    if re.search(r"ZMod\s+2", sig):
        tags.append("ZMod 2")
    if re.search(r"→\s*Bool\b|\bReg\b", sig):
        tags.append("Reg / Wire→Bool")
    if re.search(r"Fin\s+[A-Za-z0-9_]+\s*×\s*Fin\s+[A-Za-z0-9_]+", sig):
        tags.append("Fin D × Fin E")
    if re.search(r"Matrix\s+[A-Zα-ωι]\s+[A-Zα-ωι]\s+ℂ|Matrix\s*\([^)]*[×⊕][^)]*\)", sig):
        tags.append("Polymorphic Matrix")
    if re.search(r"\bOperator\b", sig):
        tags.append("Operator D")
    if re.search(r"\bMState\b", sig):
        tags.append("MState (Physlib)")
    if re.search(r"\bHermitianMat\b", sig):
        tags.append("HermitianMat (Physlib)")
    if re.search(r"unitaryGroup|𝐔\[", sig):
        tags.append("UnitaryGroup")
    if re.search(r"L2Operator|OperatorSpectralNorm|→L\[ℂ\]", sig):
        tags.append("L2Operator norm")
    if re.search(r"Frobenius|frobeniusSq|conjTranspose\s*\*\s*[A-Za-z0-9_]+\)\.trace", sig):
        tags.append("Frobenius / HS")
    if re.search(r"traceNorm", sig):
        tags.append("TraceNorm")
    if re.search(r"\[(?:Comm)?(?:Semi)?Ring\s+[A-Z]\]", sig):
        tags.append("Ring-polymorphic")
    if "ChannelMixture" in sig or "QuantumChannel" in sig:
        tags.append("Channel wrapper")
    if not tags and "Matrix" in sig:
        tags.append("Matrix")
    if not tags and module:
        tags.append("Scalar / Abstract")
    return tags


def is_bundle_decl(fqn: str, sig: str) -> bool:
    short = fqn.rsplit(".", 1)[-1]
    if BUNDLE_NAME_RE.search(short):
        return True
    # Large multi-conjunction theorem (>3 top-level ∧)
    if sig.count("∧") >= 3 and len(sig) > 450:
        return True
    return False


def build_import_graph(qatlib_root: Path) -> dict[str, tuple[int, int, int]]:
    """Compute exact (Q, M, P) transitive import counts for every Qatlib module."""
    direct: dict[str, list[str]] = {}
    qdir = qatlib_root / "Qatlib"
    for p in qdir.rglob("*.lean"):
        mod = ".".join(p.relative_to(qatlib_root).with_suffix("").parts)
        direct[mod] = IMP_RE.findall(p.read_text(errors="ignore"))

    cache: dict[str, tuple[int, int, int]] = {}

    def closure(mod: str) -> tuple[int, int, int]:
        if mod in cache:
            return cache[mod]
        seen_q: set[str] = set()
        seen_m: set[str] = set()
        seen_p: set[str] = set()
        stack = [mod]
        vis = {mod}
        while stack:
            cur = stack.pop()
            for imp in direct.get(cur, ()):
                if imp.startswith("Qatlib."):
                    seen_q.add(imp)
                    if imp not in vis:
                        vis.add(imp)
                        stack.append(imp)
                elif imp.startswith("Mathlib"):
                    seen_m.add(imp)
                elif imp.startswith(("Physlib", "QuantumInfo")):
                    seen_p.add(imp)
        res = (len(seen_q), len(seen_m), len(seen_p))
        cache[mod] = res
        return res

    for mod in direct:
        closure(mod)
    return cache


def parse_lean_file_decls(lean_path: Path, root: Path) -> list[dict]:
    """Fast source-level declaration extractor for incremental Staging overlays."""
    mod = ".".join(lean_path.relative_to(root).with_suffix("").parts)
    lines = lean_path.read_text(encoding="utf-8", errors="ignore").splitlines()
    ns_stack: list[str] = []
    pending_doc: list[str] = []
    in_doc = False
    decls: list[dict] = []

    i = 0
    n = len(lines)
    while i < n:
        line = lines[i]
        stripped = line.strip()

        # Track doc comments `/-- ... -/`
        if stripped.startswith("/--"):
            pending_doc = []
            body = stripped[3:]
            if "-/" in body:
                pending_doc.append(body.split("-/", 1)[0].strip())
                in_doc = False
            else:
                pending_doc.append(body.strip())
                in_doc = True
            i += 1
            continue
        if in_doc:
            if "-/" in stripped:
                pending_doc.append(stripped.split("-/", 1)[0].strip())
                in_doc = False
            else:
                pending_doc.append(stripped)
            i += 1
            continue

        # Track namespaces
        m_ns = NS_RE.match(line)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            pending_doc = []
            i += 1
            continue
        m_end = END_NS_RE.match(line)
        if m_end and ns_stack:
            target = m_end.group(1)
            if target is None or ns_stack[-1] == target:
                ns_stack.pop()
            elif target in ns_stack:
                while ns_stack and ns_stack[-1] != target:
                    ns_stack.pop()
                if ns_stack:
                    ns_stack.pop()
            pending_doc = []
            i += 1
            continue

        if stripped.startswith(("private ", "local ")):
            pending_doc = []
            i += 1
            continue

        m_decl = DECL_HEAD_RE.match(line)
        if m_decl:
            kind, raw_name = m_decl.group(1), m_decl.group(2)
            start_line = i + 1
            sig_parts = [line[m_decl.end():]]
            j = i + 1
            while j < n and j < i + 25:
                cur_joined = " ".join(sig_parts)
                if " :=" in cur_joined or cur_joined.rstrip().endswith(":=") or re.search(r"\bwhere\s*$", cur_joined):
                    break
                nxt = lines[j]
                if not nxt.strip():
                    break
                if DECL_HEAD_RE.match(nxt) or nxt.strip().startswith("/--"):
                    break
                sig_parts.append(nxt.strip())
                j += 1
            sig_raw = " ".join(p.strip() for p in sig_parts if p.strip())
            sig_clean = re.split(r"\s*:=\s*|\s+where\s*$", sig_raw, maxsplit=1)[0].strip()
            fqn = ".".join([*ns_stack, raw_name]) if ns_stack else raw_name
            decls.append({
                "fqn": fqn,
                "module": mod,
                "kind": "theorem" if kind == "lemma" else kind,
                "line": start_line,
                "type": sig_clean,
                "note": " ".join(p for p in pending_doc if p),
                "source": "staging_overlay",
            })
            pending_doc = []
            i = j
            continue

        if stripped and not stripped.startswith(("@[", "open ", "variable ", "omit ", "set_option ", "--")):
            pending_doc = []
        i += 1
    return decls


def discover_changed_lean_files(staging_root: Path, base_ref: str | None = None) -> list[Path]:
    """Return tracked modified/added + untracked Lean files under Qatlib/."""
    files: set[Path] = set()
    cmds = []
    if base_ref:
        cmds.append(["git", "-C", str(staging_root), "diff", "--name-only", base_ref, "--", "Qatlib/"])
    cmds.append(["git", "-C", str(staging_root), "diff", "--name-only", "--", "Qatlib/"])
    cmds.append(["git", "-C", str(staging_root), "ls-files", "--others", "--exclude-standard", "--", "Qatlib/"])
    for cmd in cmds:
        proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
        if proc.returncode == 0:
            for rel in proc.stdout.splitlines():
                if rel.endswith(".lean"):
                    p = staging_root / rel
                    if p.exists():
                        files.add(p)
    return sorted(files)


def build_index(
    staging_root: Path,
    metadata_root: Path,
    out_db: Path,
    *,
    base_ref: str | None = None,
    overlay_files: list[Path] | None = None,
    domain_concepts: list[tuple[Path, Path]] | None = None,
) -> dict:
    """Build SQLite Call Card index combining released metadata + live Staging overlay."""
    t0 = time.monotonic()
    weights = build_import_graph(staging_root)

    oi = metadata_root / "object-index"
    index_meta = json.loads((oi / "index.json").read_text())

    # Determine overlay files so we replace stale declarations for modified modules cleanly
    changed_files = discover_changed_lean_files(staging_root, base_ref=base_ref)
    if overlay_files:
        changed_files = sorted(set(changed_files) | set(overlay_files))
    overlay_mods = {
        ".".join(p.relative_to(staging_root).with_suffix("").parts) for p in changed_files
    }

    records: list[dict] = []
    for owner in sorted(index_meta["owners"]):
        if not owner.startswith(("unit/", "retained/")):
            continue
        raw = gzip.decompress((oi / f"{owner}.json.gz").read_bytes())
        data = json.loads(raw)
        for row in data["declarations"]:
            mod = row["module"]
            if not mod.startswith(("Qatlib.Concepts.", "Qatlib.Foundations.")):
                continue
            if row["kind"] == "instance":
                continue
            if mod in overlay_mods:
                continue
            q_cnt, m_cnt, p_cnt = weights.get(mod, (0, 0, 0))
            fqn = row["fqn"]
            sig = row.get("type", "") or ""
            note = row.get("note", "") or ""
            bundle = is_bundle_decl(fqn, sig)
            paper_leak = fqn.startswith("Qatlib.Papers.")
            records.append({
                "fqn": fqn,
                "module": mod,
                "kind": row["kind"],
                "line": row.get("line") or 0,
                "type": sig,
                "note": note,
                "q": q_cnt,
                "m": m_cnt,
                "p": p_cnt,
                "carriers": detect_carriers(sig, mod),
                "is_bundle": bundle,
                "paper_leak": paper_leak,
                "is_thin": (q_cnt <= 5 and p_cnt == 0 and not bundle and not paper_leak),
                "source": "metadata",
            })

    # Add live Staging overlay declarations
    overlay_count = 0
    for lf in changed_files:
        for d in parse_lean_file_decls(lf, staging_root):
            mod = d["module"]
            if not mod.startswith(("Qatlib.Concepts.", "Qatlib.Foundations.")):
                continue
            q_cnt, m_cnt, p_cnt = weights.get(mod, (0, 0, 0))
            fqn = d["fqn"]
            sig = d["type"]
            bundle = is_bundle_decl(fqn, sig)
            paper_leak = fqn.startswith("Qatlib.Papers.")
            records.append({
                "fqn": fqn,
                "module": mod,
                "kind": d["kind"],
                "line": d["line"],
                "type": sig,
                "note": d["note"],
                "q": q_cnt,
                "m": m_cnt,
                "p": p_cnt,
                "carriers": detect_carriers(sig, mod),
                "is_bundle": bundle,
                "paper_leak": paper_leak,
                "is_thin": (q_cnt <= 5 and p_cnt == 0 and not bundle and not paper_leak),
                "source": "staging_overlay",
            })
            overlay_count += 1

    # Optional cross-repo domain concepts
    domain_count = 0
    if domain_concepts:
        for repo_root, concepts_dir in domain_concepts:
            for lf in sorted(concepts_dir.rglob("*.lean")):
                imps = IMP_RE.findall(lf.read_text(errors="ignore"))
                q_cnt = sum(1 for x in imps if x.startswith("Qatlib."))
                m_cnt = sum(1 for x in imps if x.startswith("Mathlib"))
                p_cnt = sum(1 for x in imps if x.startswith(("Physlib", "QuantumInfo")))
                for d in parse_lean_file_decls(lf, repo_root):
                    fqn = d["fqn"]
                    sig = d["type"]
                    bundle = is_bundle_decl(fqn, sig)
                    records.append({
                        "fqn": fqn,
                        "module": d["module"],
                        "kind": d["kind"],
                        "line": d["line"],
                        "type": sig,
                        "note": d["note"],
                        "q": q_cnt,
                        "m": m_cnt,
                        "p": p_cnt,
                        "carriers": detect_carriers(sig, d["module"]),
                        "is_bundle": bundle,
                        "paper_leak": False,
                        "is_thin": (q_cnt <= 5 and p_cnt == 0 and not bundle),
                        "source": f"domain:{repo_root.name}",
                    })
                    domain_count += 1

    out_db.parent.mkdir(parents=True, exist_ok=True)
    if out_db.exists():
        out_db.unlink()

    con = sqlite3.connect(str(out_db))
    con.executescript("""
        PRAGMA journal_mode=OFF;
        PRAGMA synchronous=OFF;
        CREATE TABLE meta (key TEXT PRIMARY KEY, value TEXT NOT NULL);
        CREATE TABLE cards (
            id INTEGER PRIMARY KEY,
            fqn TEXT NOT NULL,
            short TEXT NOT NULL,
            module TEXT NOT NULL,
            kind TEXT NOT NULL,
            line INTEGER NOT NULL,
            type TEXT NOT NULL,
            note TEXT NOT NULL,
            q INTEGER NOT NULL,
            m INTEGER NOT NULL,
            p INTEGER NOT NULL,
            carriers TEXT NOT NULL,
            is_bundle INTEGER NOT NULL,
            paper_leak INTEGER NOT NULL,
            is_thin INTEGER NOT NULL,
            source TEXT NOT NULL
        );
        CREATE TABLE postings (
            term TEXT NOT NULL,
            card_id INTEGER NOT NULL,
            weight REAL NOT NULL
        );
    """)

    rows_sql = []
    postings_sql = []
    for idx, rec in enumerate(records, 1):
        short = rec["fqn"].rsplit(".", 1)[-1]
        rows_sql.append((
            idx, rec["fqn"], short, rec["module"], rec["kind"], rec["line"],
            rec["type"], rec["note"], rec["q"], rec["m"], rec["p"],
            json.dumps(rec["carriers"], ensure_ascii=False),
            int(rec["is_bundle"]), int(rec["paper_leak"]), int(rec["is_thin"]),
            rec["source"],
        ))
        short_toks = tokenize(short)
        path_toks = tokenize(rec["fqn"] + " " + rec["module"])
        doc_toks = tokenize(rec["note"])
        type_toks = tokenize(rec["type"])
        all_toks = short_toks | path_toks | doc_toks | type_toks
        for tok in all_toks:
            w = 0.0
            if tok in short_toks:
                w = max(w, 6.0)
            if tok in path_toks:
                w = max(w, 2.5)
            if tok in doc_toks:
                w = max(w, 2.5)
            if tok in type_toks:
                w = max(w, 2.0)
            postings_sql.append((tok, idx, w))

    con.executemany(
        "INSERT INTO cards VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)", rows_sql
    )
    con.executemany("INSERT INTO postings VALUES (?,?,?)", postings_sql)
    con.execute("CREATE INDEX idx_postings_term ON postings(term)")
    con.execute("CREATE INDEX idx_cards_fqn ON cards(fqn)")
    con.execute("CREATE INDEX idx_cards_mod ON cards(module)")

    summary = {
        "total_cards": len(records),
        "overlay_files": len(changed_files),
        "overlay_decls": overlay_count,
        "domain_decls": domain_count,
        "thin_leaves": sum(1 for r in records if r["is_thin"]),
        "bundles": sum(1 for r in records if r["is_bundle"]),
        "elapsed_sec": round(time.monotonic() - t0, 2),
    }
    con.execute("INSERT INTO meta VALUES ('summary', ?)", (json.dumps(summary),))
    con.commit()
    con.close()
    return summary


def update_overlay(
    staging_root: Path,
    db_path: Path,
    *,
    base_ref: str | None = None,
    overlay_files: list[Path] | None = None,
) -> dict:
    """Fast (<2s) incremental overlay update into an existing Call Card SQLite DB."""
    t0 = time.monotonic()
    changed_files = discover_changed_lean_files(staging_root, base_ref=base_ref)
    if overlay_files:
        changed_files = sorted(set(changed_files) | set(overlay_files))
    if not changed_files:
        return {"overlay_files": 0, "overlay_decls": 0, "elapsed_sec": round(time.monotonic() - t0, 2)}

    # Compute (Q, M, P) only for the transitive cones of changed_files
    qdir = staging_root / "Qatlib"
    mod_cache: dict[str, list[str]] = {}

    def get_direct(mod: str) -> list[str]:
        if mod not in mod_cache:
            p = staging_root / Path(*mod.split(".")).with_suffix(".lean")
            mod_cache[mod] = IMP_RE.findall(p.read_text(errors="ignore")) if p.exists() else []
        return mod_cache[mod]

    def closure(mod: str) -> tuple[int, int, int]:
        seen_q, seen_m, seen_p = set(), set(), set()
        stack, vis = [mod], {mod}
        while stack:
            cur = stack.pop()
            for imp in get_direct(cur):
                if imp.startswith("Qatlib."):
                    seen_q.add(imp)
                    if imp not in vis:
                        vis.add(imp)
                        stack.append(imp)
                elif imp.startswith("Mathlib"):
                    seen_m.add(imp)
                elif imp.startswith(("Physlib", "QuantumInfo")):
                    seen_p.add(imp)
        return len(seen_q), len(seen_m), len(seen_p)

    con = sqlite3.connect(str(db_path))
    overlay_mods = [
        ".".join(p.relative_to(staging_root).with_suffix("").parts) for p in changed_files
    ]
    # Remove stale rows for overlay modules
    for mod in overlay_mods:
        old_ids = [r[0] for r in con.execute("SELECT id FROM cards WHERE module = ?", (mod,)).fetchall()]
        if old_ids:
            ph = ",".join("?" * len(old_ids))
            con.execute(f"DELETE FROM postings WHERE card_id IN ({ph})", old_ids)
            con.execute(f"DELETE FROM cards WHERE id IN ({ph})", old_ids)

    next_id = (con.execute("SELECT MAX(id) FROM cards").fetchone()[0] or 0) + 1
    added = 0
    for lf in changed_files:
        for d in parse_lean_file_decls(lf, staging_root):
            mod = d["module"]
            if not mod.startswith(("Qatlib.Concepts.", "Qatlib.Foundations.")):
                continue
            q_cnt, m_cnt, p_cnt = closure(mod)
            fqn = d["fqn"]
            short = fqn.rsplit(".", 1)[-1]
            sig = d["type"]
            note = d["note"]
            bundle = is_bundle_decl(fqn, sig)
            paper_leak = fqn.startswith("Qatlib.Papers.")
            is_th = (q_cnt <= 5 and p_cnt == 0 and not bundle and not paper_leak)
            carriers = detect_carriers(sig, mod)
            cid = next_id
            next_id += 1
            con.execute(
                "INSERT INTO cards VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                (
                    cid, fqn, short, mod, d["kind"], d["line"], sig, note,
                    q_cnt, m_cnt, p_cnt, json.dumps(carriers, ensure_ascii=False),
                    int(bundle), int(paper_leak), int(is_th), "staging_overlay",
                ),
            )
            short_toks = tokenize(short)
            path_toks = tokenize(fqn + " " + mod)
            doc_toks = tokenize(note)
            type_toks = tokenize(sig)
            postings = []
            for tok in short_toks | path_toks | doc_toks | type_toks:
                w = 0.0
                if tok in short_toks:
                    w = max(w, 6.0)
                if tok in path_toks:
                    w = max(w, 2.5)
                if tok in doc_toks:
                    w = max(w, 2.5)
                if tok in type_toks:
                    w = max(w, 2.0)
                postings.append((tok, cid, w))
            con.executemany("INSERT INTO postings VALUES (?,?,?)", postings)
            added += 1

    con.commit()
    con.close()
    return {
        "overlay_files": len(changed_files),
        "overlay_decls": added,
        "elapsed_sec": round(time.monotonic() - t0, 2),
    }


def hygiene_multiplier(q: int, p: int, is_bundle: bool, paper_leak: bool, source: str) -> float:
    if q <= 2:
        mult = 1.30
    elif q <= 5:
        mult = 1.20
    elif q <= 15:
        mult = 1.05
    elif q <= 35:
        mult = 0.95
    elif q < 80:
        mult = 0.80
    else:
        mult = 0.60
    if p > 0:
        mult *= 0.95
    if is_bundle:
        mult *= 0.62
    if paper_leak:
        mult *= 0.85
    if source == "staging_overlay":
        mult *= 1.05
    return mult


def query_index(
    db_path: Path,
    q: str,
    *,
    limit: int = 5,
    max_q: int | None = None,
    carrier: str | None = None,
    include_bundles: bool = True,
    kinds: set[str] | None = None,
) -> list[dict]:
    con = sqlite3.connect(str(db_path))
    n_cards = con.execute("SELECT COUNT(*) FROM cards").fetchone()[0]

    raw_toks = tokenize(q)
    expanded: dict[str, float] = {}
    for t in raw_toks:
        expanded[t] = 1.0
        for syn in SYNONYM_MAP.get(t, ()):
            if syn not in expanded:
                expanded[syn] = 0.45

    scores: Counter[int] = Counter()
    matched_raw: dict[int, set[str]] = defaultdict(set)

    for tok, q_boost in expanded.items():
        rows = con.execute(
            "SELECT card_id, weight FROM postings WHERE term = ?", (tok,)
        ).fetchall()
        if not rows:
            continue
        idf = 1.0 + math.log((n_cards + 1.0) / (len(rows) + 1.0))
        for cid, w in rows:
            scores[cid] += q_boost * w * idf
            if q_boost >= 1.0:
                matched_raw[cid].add(tok)

    # Exact FQN / short-name bonus
    exact = con.execute(
        "SELECT id FROM cards WHERE fqn = ? OR short = ?", (q.strip(), q.strip())
    ).fetchall()
    for (cid,) in exact:
        scores[cid] += 10000.0

    # Fetch top 250 lexical candidates to apply exact Call Card hygiene & filters
    top_ids = [cid for cid, _ in scores.most_common(250)]
    if not top_ids:
        con.close()
        return []

    placeholders = ",".join("?" * len(top_ids))
    card_rows = {
        r[0]: r
        for r in con.execute(
            f"SELECT id, fqn, short, module, kind, line, type, note, q, m, p, carriers, is_bundle, paper_leak, is_thin, source "
            f"FROM cards WHERE id IN ({placeholders})",
            top_ids,
        ).fetchall()
    }
    con.close()

    ranked = []
    for cid in top_ids:
        r = card_rows[cid]
        _, fqn, short, mod, kind, line, sig, note, q_cnt, m_cnt, p_cnt, carriers_json, is_b, p_leak, is_th, src = r
        if max_q is not None and q_cnt > max_q:
            continue
        if not include_bundles and is_b:
            continue
        if kinds and kind not in kinds:
            continue
        carriers = json.loads(carriers_json)
        if carrier and not any(carrier.lower() in c.lower() for c in carriers):
            continue
        coverage_bonus = 1.0 + 0.08 * len(matched_raw[cid])
        mult = hygiene_multiplier(q_cnt, p_cnt, bool(is_b), bool(p_leak), src)
        final_score = scores[cid] * coverage_bonus * mult
        badges = []
        if is_th:
            badges.append("THIN-LEAF")
        if q_cnt >= 50:
            badges.append(f"HEAVY-Q={q_cnt}")
        if is_b:
            badges.append("OPAQUE-BUNDLE")
        if p_leak:
            badges.append("PAPER-NS-LEAK")
        if src != "metadata":
            badges.append(src.upper())
        ranked.append({
            "score": round(final_score, 2),
            "fqn": fqn,
            "module": mod,
            "line": line,
            "kind": kind,
            "type": sig,
            "note": note,
            "weights": {"Q": q_cnt, "M": m_cnt, "P": p_cnt},
            "carriers": carriers,
            "badges": badges,
            "is_thin": bool(is_th),
            "is_bundle": bool(is_b),
            "source": src,
        })

    ranked.sort(key=lambda item: (-item["score"], item["weights"]["Q"], item["fqn"]))
    for idx, item in enumerate(ranked[:limit], 1):
        item["rank"] = idx
    return ranked[:limit]


def format_call_card(item: dict) -> str:
    w = item["weights"]
    badges = " ".join(f"[{b}]" for b in item["badges"]) if item["badges"] else "[STANDARD]"
    carriers = ", ".join(item["carriers"]) if item["carriers"] else "—"
    lines = [
        f"#{item['rank']} {item['fqn']} ({item['kind']})  score={item['score']}  {badges}",
        f"    import : {item['module']}  (L{item['line']})  weights=(Q={w['Q']}, M={w['M']}, P={w['P']})",
        f"    carrier: {carriers}",
        f"    type   : {item['type']}",
    ]
    if item["note"]:
        lines.append(f"    note   : {item['note'][:240]}")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Stage 1 Staging Call Card fast-export and retrieval")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_exp = sub.add_parser("export", help="Build fast local Staging Call Card SQLite index")
    p_exp.add_argument("--staging-root", type=Path, required=True)
    p_exp.add_argument("--metadata-root", type=Path, required=True)
    p_exp.add_argument("--out", type=Path, required=True)
    p_exp.add_argument("--base-ref", type=str, default=None)
    p_exp.add_argument("--domain-concepts", action="append", default=[],
                       help="Optional repo_root:concepts_subdir pair for cross-repo concept view")

    p_upd = sub.add_parser("update", help="Incrementally overlay changed Staging .lean files (<2s)")
    p_upd.add_argument("--staging-root", type=Path, required=True)
    p_upd.add_argument("--db", type=Path, required=True)
    p_upd.add_argument("--base-ref", type=str, default=None)

    p_q = sub.add_parser("query", help="Query Call Card index")
    p_q.add_argument("--db", type=Path, required=True)
    p_q.add_argument("--limit", type=int, default=5)
    p_q.add_argument("--max-q", type=int, default=None)
    p_q.add_argument("--carrier", type=str, default=None)
    p_q.add_argument("--no-bundles", action="store_true")
    p_q.add_argument("--json", action="store_true")
    p_q.add_argument("text", type=str)

    args = parser.parse_args(argv)
    if args.cmd == "export":
        doms = []
        for spec in args.domain_concepts:
            root_s, sub_s = spec.split(":", 1)
            doms.append((Path(root_s), Path(root_s) / sub_s))
        summary = build_index(
            args.staging_root,
            args.metadata_root,
            args.out,
            base_ref=args.base_ref,
            domain_concepts=doms or None,
        )
        print(json.dumps(summary, indent=2))
        return 0

    if args.cmd == "update":
        summary = update_overlay(args.staging_root, args.db, base_ref=args.base_ref)
        print(json.dumps(summary, indent=2))
        return 0

    hits = query_index(
        args.db,
        args.text,
        limit=args.limit,
        max_q=args.max_q,
        carrier=args.carrier,
        include_bundles=not args.no_bundles,
    )
    if args.json:
        print(json.dumps(hits, indent=2, ensure_ascii=False))
    else:
        for h in hits:
            print(format_call_card(h))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
