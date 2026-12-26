#!/usr/bin/env python3
"""Unified 7-field Call Card + Scoped retriever for Qatlib Staging and Public snapshots.

Combines:
  - Portable lexical + bilingual-note scoped retrieval (stemming, Chinese bigrams,
    gated application notes, and dual-view Top-10 expansion);
  - Non-destructive interface hygiene awareness (thin-leaf tie-breaking, opaque-bundle
    demotion without crushing valid Concepts theorems);
  - Pin-verified `object-index` ingestion + live incremental Staging overlay with a
    `let`-aware multiline Lean signature parser (never truncating `let` expressions in types);
  - Structured 7-field Call Card output:
      1. FQN, kind, score, and hygiene badges
      2. Exact `import` module (+ line), suggested `open` namespace, and `(Q, M, P)` weights
      3. Detected carrier / norm / convention tags
      4. Full untruncated Lean type signature
      5. Cross-file key precondition summary extracted from the type
      6. Docstring + curated application scope note
      7. Linked `literature_errata` anchors from `qatlib-metadata`
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from contextlib import closing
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

DEFAULT_NOTES_DIR = Path(__file__).resolve().parent / "call_card_notes"

# Low specificity terms common in release pages, identifiers, and prose.
SKIP = frozenset(
    "of in with is an and over the at to via on from by for are if as all which "
    "nonempty any can this within given has have then let when where be that qatlib "
    "concepts foundations type finset inst typeclass".split()
)

# Normalized vocabulary categories (aliases share one canonical posting).
CATEGORIES: tuple[str, ...] = (
    "cnot cx controllednot",
    "hamming hamwt",
    "ancilla ancillas ancillary ancillae",
    "cleanup uncompute uncomputation uncomputes",
    "reverse reversed reversal undo",
    "unitary unitaries unitarity",
    "operator operators",
    "qubit qubits",
    "bit bits",
    "tensor kronecker kron",
    "select selector selection selecting multiplexed",
    "prepare prepares preparing preparation",
    "linearcombination lcu",
    "compress compressing compression compressed",
    "normalization normalize normalisation normalise",
    "encoding encodings encode encoded",
    "probability probabilities prob",
    "shift shifts shifting",
    "count counts counting",
    "matrix matrices",
    "hermitian hermiticity selfadjoint",
    "norm norms",
    "eigenvalue eigenvalues",
    "density densities",
    "word words",
    "register registers",
    "marginal marginals",
    "weights weight weighted",
    "square squared sq",
    "gate gates",
    "sample samples sampling",
    "xor exclusiveor",
    "shadow shadows",
    "pauli paulis",
    "estimate estimator estimators estimates",
    "biased bias",
    "average mean",
    "basis bases",
    "independent independence",
    "column columns",
    "row rows",
    "involutive involution",
    "control controlled controls",
    "product products",
    "success succeeds",
    "error errors",
    "rankone pureprojector",
    "entropy entropies",
    "trace tr",
)
ALIAS: dict[str, str] = {v: s.split()[0] for s in CATEGORIES for v in s.split()}

# Domain-general secondary recall synonyms (gentle fallback boost; never overrides exact hits).
SECONDARY_SYNONYM_GROUPS: tuple[tuple[str, ...], ...] = (
    ("twirl", "twirling", "conjugation", "conj"),
    ("dephasing", "dephase", "diagonal"),
    ("dilation", "fromblocks", "hermitiandilation"),
    ("commutant", "centralizer", "scalar"),
    ("separable", "isseparablestate", "isseparablemixed", "ppt"),
    ("partialtranspose", "transpose", "ppt"),
    ("partialtrace", "discard", "marginal"),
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
SECONDARY_SYNONYMS: dict[str, list[str]] = defaultdict(list)
for _grp in SECONDARY_SYNONYM_GROUPS:
    for _tok in _grp:
        _canon = ALIAS.get(_tok, _tok)
        for _other in _grp:
            _oc = ALIAS.get(_other, _other)
            if _oc != _canon and _oc not in SECONDARY_SYNONYMS[_canon]:
                SECONDARY_SYNONYMS[_canon].append(_oc)

# Vocabulary triggers gating domain-scoped application notes.
SCOPED_DOMAINS: dict[str, str] = {
    "ProgramKit": (
        r"oracle|unitary|decoder|readout|circuit|adjoint|program|bidirectional"
        r"|\binverse[-\s]+(?:access|quer(?:y|ies)|calls?)\b"
        r"|\bpovms?\b|\bstopping[-\s]+(?:times?|rules?)\b|\badaptive[-\s]+measurements?\b"
        r"|\bports?\b|\bmultiplex(?:ed|ing)?\b|\brewire\b|\brelabel\b|\bprice(?:d|s)?\b|\bbill(?:ing)?\b"
        r"|\b(?:copy|copies|measurements?)\b.{0,48}\b(?:adaptive|budget|cost|event|outcomes?|registers?|stopping)\b"
        r"|\b(?:adaptive|blocks?|cost|deadline|fixed|fresh|measurements?|probability|state|within)\b.{0,48}\bcopies\b"
        r"|副本.{0,20}(?:寄存器|测量|预算|停机|代价|消耗|概率|联合|开销|分组)"
        r"|(?:测量|分支|停机|代价|消耗|结果|样本|多份|独立).{0,20}副本"
        r"|测量结果.{0,16}(?:编号|重标记|权重)|测量.{0,12}(?:坐标|拉回)|自适应测量"
        r"|预言机|酉|读出|线路|程序|解码|伴随|逆访问|正逆(?:向|访问|制备|调用|查询)"
        r"|双向(?:访问|调用|查询)|总变差.{0,16}查询|查询.{0,16}总变差"
        r"|端口|重排|重命名|多路选择|分账|计费"
    ),
    "BellSampling": r"bell|stabilizer|conjugat|pauli|贝尔|稳定子|共轭|泡利",
    "AmplitudeCore": r"amplitude|grover|iqae|amplif|preparation|振幅|幅度|放大|制备",
    "CoherentSim": r"amplif|oaa|discard|ancilla|trace.?norm|放大|丢弃|辅助|迹范数",
    "BlockEncoding": r"\blcu\b|\bcoefficients?\b|block.?encod|unitar(?:ies|y)|\bselect\b|onLabel|系数|酉|块编码|选择算子",
    "MpsAdaptation": r"majorana|jordan.?wigner|fermio|anticommut|马约拉纳|费米|反交换|约旦维格纳",
    "MonteCarloMean": (
        r"\bbinary\b|variation|distributions?|mass functions?|bernoulli"
        r"|\bmedians?\b|\btrace[-\s]+exp(?:onential)?\b|\bmatrix[-\s]+mgf\b|\bmgf\b"
        r"|\bgolden[-\s]+thompson\b|\bmartingale\b|\bshadows?\b"
        r"|二值|概率|总变差|分布|中位数|迹指数|矩阵矩母函数|集中不等式|经典影子"
    ),
    "MixedFidelity": r"fidelity|trace.?distance|postselect|conditional.?(?:pure|state)|scaled.?(?:pure|error)|branch.?length|后选择|条件态|迹距离|保真度|缩放误差",
    "MbqcFlow": r"\bcz\b|controlled.?z|networkCz|受控Z|对角相位门",
    "ClusterPatterns": r"\bcz\b|controlled.?z|hadamard.*cnot|cnot.*hadamard|mbqcCnot|受控Z|阿达玛共轭",
    "CircuitImpl": r"\bcnot\b|\bcx\b|commut|wire.?gate|diagonal.?gate|单线门|换序|控制位",
    "RandCompile": r"q.?drift|hamiltonian|diamond|randomi[zs]ed|哈密顿|随机模拟|钻石",
    "ReferenceError": r"q.?drift|channel|mixture|量子信道|混合信道",
    "SchattenDiamond": r"diamond|channel|trace.?norm|信道|钻石|金刚石|迹范数",
}
SCOPED_TRIGGERS: dict[str, re.Pattern[str]] = {
    k: re.compile(v, re.I) for k, v in SCOPED_DOMAINS.items()
}

# Key mathematical precondition patterns surfaced in Call Card Field 5.
PRECONDITION_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("Unitary", re.compile(r"\bunitaryGroup\b|𝐔\[|\bisU\b|\bIsUnitary\b")),
    ("Isometry", re.compile(r"\bIsIsometry\b|ᴴ\s*\*\s*[A-Za-z0-9_]+\s*=\s*1")),
    ("Hermitian", re.compile(r"\bIsHermitian\b|[A-Za-z0-9_]+ᴴ\s*=\s*[A-Za-z0-9_]+")),
    ("Involution (G²=1)", re.compile(r"\b([A-Za-z0-9_]+)\s*\*\s*\1\s*=\s*1")),
    ("PosSemidef / PSD", re.compile(r"\bPosSemidef\b")),
    ("PosDef", re.compile(r"\bPosDef\b")),
    ("DensityOperator / Tr=1", re.compile(r"\bIsDensityOperator\b|\.trace\s*=\s*1|Matrix\.trace\s+\S+\s*=\s*1")),
    ("Normalized state", re.compile(r"\bNormalized\b")),
    ("BlockEncoding", re.compile(r"\b(?:Is)?BlockEncoding\b")),
    ("MomentCondition", re.compile(r"\bMomentCondition\b|/\s*\S+\s*\^\s*\(\s*2\s*\*")),
    ("NodesDistinct / Injective", re.compile(r"\bNodesDistinct\b|\bFunction\.Injective\b")),
    ("CPTP / Channel", re.compile(r"\bCompletelyPositive\b|\bTracePreserving\b|\bIsQuantumChannel\b")),
    ("Commuting / Anticomm", re.compile(r"\bCommute\b|\b([A-Za-z0-9_]+)\s*\*\s*([A-Za-z0-9_]+)\s*(?:=|\+)\s*\2\s*\*\s*\1")),
    ("Nonnegative / Positive bound", re.compile(r"\b0\s*[≤<]\s*[A-Za-zα-ωεδηΛτκ]")),
)


def tokenize(text: str) -> set[str]:
    """Portable lexical + alias + Chinese-bigram tokenizer."""
    s = re.sub(r"([A-Z])([A-Z][a-z])", r"\1 \2", text)
    s = re.sub(r"([a-z0-9])([A-Z])", r"\1 \2", s).lower()
    s = re.sub(r"\bcontrolled[-_ ]+not\b", "cnot", s)
    s = re.sub(r"\b(c|cc)[-_ ]+not\b", r"\1not", s)
    s = re.sub(r"\b(c|cc)[-_ ]+x\b", r"\1x", s)
    terms: list[str] = []
    for w in re.findall(r"[a-z][a-z0-9]*|[\u4e00-\u9fff]+", s):
        if w in SKIP:
            continue
        if "\u4e00" <= w[0] <= "\u9fff":
            terms.extend(w[i:i + 2] for i in range(len(w) - 1))
        elif len(w) > 1:
            terms.append(ALIAS.get(w, w))
    if "linear" in terms and "combination" in terms:
        terms.append("linearcombination")
    if "rank" in terms and "one" in terms:
        terms.append("rankone")
    return set(terms)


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
    if re.search(r"traceNorm|SchattenOne", sig):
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


def detect_preconditions(sig: str) -> list[str]:
    """Extract concise non-trivial mathematical precondition tags from a type signature."""
    found: list[str] = []
    for label, pat in PRECONDITION_PATTERNS:
        if pat.search(sig):
            found.append(label)
    return found


def suggest_open(fqn: str) -> str:
    """Return suggested `open <Namespace>` prefix for an FQN, or empty string if root."""
    if "." not in fqn:
        return ""
    ns = fqn.rsplit(".", 1)[0]
    return ns if ns != "Qatlib" else ""


def is_bundle_decl(fqn: str, sig: str = "") -> bool:
    """True only for opaque bundle names (`g*`, `clause*`, `theorem*`, `*_consumer`).

    Descriptive multi-conjunction theorems are NOT penalized as opaque bundles.
    """
    short = fqn.rsplit(".", 1)[-1]
    return bool(BUNDLE_NAME_RE.search(short))


def _split_top_level_def_body(text: str, kind: str) -> tuple[str, bool]:
    """Return `(signature_prefix, found_terminator)` ignoring `:=` inside `let` bindings."""
    pending_lets = 0
    depth = 0
    in_str = False
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            i += 1
            continue
        if ch in "([{":
            depth += 1
            i += 1
            continue
        if ch in ")]}":
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            if (
                text[i:i + 3] == "let"
                and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_"))
                and (i + 3 == n or not (text[i + 3].isalnum() or text[i + 3] == "_"))
            ):
                pending_lets += 1
                i += 3
                continue
            if text[i:i + 2] == ":=":
                if pending_lets > 0:
                    pending_lets -= 1
                    i += 2
                    continue
                return text[:i].strip(), True
            if kind in ("structure", "class", "inductive"):
                if (
                    text[i:i + 5] == "where"
                    and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_"))
                    and (i + 5 == n or not (text[i + 5].isalnum() or text[i + 5] == "_"))
                ):
                    return text[:i].strip(), True
        i += 1
    return text.strip(), False


def parse_lean_file_decls(lean_path: Path, root: Path) -> list[dict]:
    """Fast source-level declaration extractor with `let`-aware multiline type parsing."""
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
            sig_clean = ""
            while True:
                joined = " ".join(p.strip() for p in sig_parts if p.strip())
                sig_clean, done = _split_top_level_def_body(joined, kind)
                if done or j >= n or j >= i + 45:
                    break
                nxt = lines[j]
                if not nxt.strip():
                    break
                if DECL_HEAD_RE.match(nxt) or nxt.strip().startswith("/--"):
                    break
                sig_parts.append(nxt)
                j += 1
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


def build_import_graph(qatlib_root: Path, *, shared_only: bool = False) -> dict[str, tuple[int, int, int]]:
    """Compute (Q, M, P) transitively, following all imports from the selected roots."""
    direct: dict[str, list[str]] = {}
    qdir = qatlib_root / "Qatlib"
    roots = (qdir / "Concepts", qdir / "Foundations") if shared_only else (qdir,)
    for root in roots:
        for p in root.rglob("*.lean"):
            mod = ".".join(p.relative_to(qatlib_root).with_suffix("").parts)
            direct[mod] = IMP_RE.findall(p.read_text(encoding="utf-8", errors="ignore"))

    def imports(mod: str) -> list[str]:
        if mod not in direct:
            path = qatlib_root / Path(*mod.split(".")).with_suffix(".lean")
            direct[mod] = IMP_RE.findall(path.read_text(encoding="utf8")) if path.is_file() else []
        return direct[mod]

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
            for imp in imports(cur):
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

    for mod in list(direct):
        closure(mod)
    return cache


def load_usage_notes(notes_dir: Path | None) -> tuple[dict[str, tuple[str, str]], dict[str, set[str]]]:
    """Load base (`base-uses.txt`) and gated (`wave-uses.txt`) bilingual usage notes."""
    if notes_dir is None or not notes_dir.is_dir():
        return {}, {}

    def parse_file(p: Path) -> dict[str, tuple[str, str]]:
        rows: dict[str, tuple[str, str]] = {}
        if not p.is_file():
            return rows
        for line in p.read_text(encoding="utf-8").splitlines():
            if not line.strip() or line.startswith("#"):
                continue
            name, tags, clause = line.split("|", 2)
            rows[name] = (tags.strip(), clause.strip())
        return rows

    base_rows = parse_file(notes_dir / "base-uses.txt")
    wave_rows = parse_file(notes_dir / "wave-uses.txt")
    merged: dict[str, tuple[str, str]] = dict(base_rows)
    base_tokens = {n: tokenize(tags) for n, (tags, _) in base_rows.items()}
    for n, (tags, clause) in wave_rows.items():
        if n in merged:
            pt, pc = merged[n]
            merged[n] = (f"{pt} {tags}".strip(), f"{pc} {clause}".strip())
        else:
            merged[n] = (tags, clause)
    gated_tokens: dict[str, set[str]] = {}
    for n, (tags, _) in wave_rows.items():
        new_toks = tokenize(tags) - base_tokens.get(n, set())
        if new_toks:
            gated_tokens[n] = new_toks
    return merged, gated_tokens


def load_errata_index(metadata_root: Path) -> dict[str, list[dict]]:
    """Build FQN -> linked literature_errata anchor summaries from metadata/papers/*.json."""
    papers_dir = metadata_root / "metadata" / "papers"
    if not papers_dir.is_dir():
        return {}
    by_fqn: dict[str, list[dict]] = defaultdict(list)
    for pf in sorted(papers_dir.glob("*.json")):
        try:
            doc = json.loads(pf.read_text(encoding="utf-8"))
        except Exception:
            continue
        errs = doc.get("errata") or doc.get("literature_errata") or []
        if not errs:
            continue
        pid = doc.get("id") or pf.stem
        claim_to_fqns: dict[str, set[str]] = defaultdict(set)
        for tb in doc.get("theorem_bindings") or []:
            fqn = tb.get("fqn")
            if not isinstance(fqn, str):
                continue
            for cid in tb.get("claims") or []:
                claim_to_fqns[cid].add(fqn)
        for e in errs:
            anchor = {
                "paper": pid,
                "id": e.get("id", ""),
                "classification": e.get("classification", ""),
                "locator": (e.get("source") or {}).get("locator", ""),
                "summary": (e.get("summary") or "")[:200],
            }
            targets: set[str] = set()
            for ev in e.get("lean_evidence") or []:
                if isinstance(ev, dict) and isinstance(ev.get("fqn"), str):
                    targets.add(ev["fqn"])
            for cid in e.get("claims") or []:
                targets.update(claim_to_fqns.get(cid, ()))
            for fqn in targets:
                if anchor not in by_fqn[fqn]:
                    by_fqn[fqn].append(anchor)
    return dict(by_fqn)


def discover_changed_lean_files(
    staging_root: Path,
    base_ref: str | None = None,
    indexed_modules: set[str] | None = None,
    *,
    include_removed: bool = False,
) -> list[Path]:
    """Return modified/added/untracked Qatlib/*.lean files, plus any shared files missing from object-index."""
    files: set[Path] = set()
    # Include both ends of a move so old declarations are retired.
    diff = ["git", "-C", str(staging_root), "diff", "-z", "--name-only", "--no-renames"]
    if base_ref:
        cmds = [[*diff, base_ref, "--", "Qatlib/"]]
    else:
        cmds = [[*diff, "--", "Qatlib/"], [*diff, "--cached", "--", "Qatlib/"]]
    cmds.append(["git", "-C", str(staging_root), "ls-files", "-z", "--others", "--exclude-standard", "--", "Qatlib/"])
    for cmd in cmds:
        proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
        if proc.returncode and base_ref:
            raise ValueError(f"Cannot inspect the staging delta at {base_ref}: {proc.stderr.strip()}")
        if proc.returncode == 0:
            for rel in proc.stdout.split("\0"):
                if rel.endswith(".lean"):
                    p = staging_root / rel
                    if p.is_file() or include_removed:
                        files.add(p)
    # Catch any Concepts/Foundations module present in staging_root but absent from object-index
    if indexed_modules is not None:
        for sub in ("Foundations", "Concepts"):
            d = staging_root / "Qatlib" / sub
            if d.is_dir():
                for p in d.rglob("*.lean"):
                    mod = ".".join(p.relative_to(staging_root).with_suffix("").parts)
                    if mod not in indexed_modules:
                        files.add(p)
    return sorted(files)


def _git_head(repo: Path) -> str:
    proc = subprocess.run(
        ["git", "-C", str(repo), "rev-parse", "HEAD"],
        capture_output=True, text=True, check=False,
    )
    return proc.stdout.strip() if proc.returncode == 0 else ""


def card_postings(
    idx: int, fqn: str, module: str, sig: str, note: str,
    usage_notes: dict[str, tuple[str, str]], gated_note_tokens: dict[str, set[str]],
) -> tuple[list[tuple], list[tuple]]:
    """Use the same lexical and scoped weights on export and incremental update."""
    entries: dict[str, float] = {}
    for text, weight in ((sig, 1.0), (fqn + " " + module, 1.45),
                         (note, 2.4), (fqn.rsplit(".", 1)[-1], 4.4)):
        for tok in tokenize(text):
            entries[tok] = weight
    scoped = []
    if fqn in usage_notes:
        tags, _ = usage_notes[fqn]
        gated = gated_note_tokens.get(fqn, set())
        parts = fqn.split(".")
        component = parts[2] if len(parts) > 2 else ""
        for tok in tokenize(tags):
            delta = 3.6 - entries.get(tok, 0.0)
            if delta > 0:
                domain = component if tok in gated and component in SCOPED_TRIGGERS else ""
                scoped.append((tok, idx, delta, domain))
    return [(tok, idx, weight) for tok, weight in entries.items()], scoped


def build_index(
    staging_root: Path,
    metadata_root: Path,
    out_db: Path,
    *,
    base_ref: str | None = None,
    expected_commit: str | None = None,
    strict_pin: bool = False,
    overlay_files: list[Path] | None = None,
    notes_dir: Path | None = None,
    domain_concepts: list[tuple[Path, Path]] | None = None,
) -> dict:
    """Build SQLite Call Card index combining released metadata + live Staging overlay + notes + errata."""
    t0 = time.monotonic()
    oi = metadata_root / "object-index"
    index_meta = json.loads((oi / "index.json").read_text(encoding="utf-8"))
    oi_code = index_meta.get("code", "")
    if expected_commit and strict_pin and oi_code != expected_commit:
        raise ValueError(
            f"object-index pin mismatch: index.json code={oi_code} != expected={expected_commit}"
        )

    weights = build_import_graph(staging_root, shared_only=True)
    errata_map = load_errata_index(metadata_root)
    if notes_dir is None and DEFAULT_NOTES_DIR.is_dir():
        notes_dir = DEFAULT_NOTES_DIR
    usage_notes, gated_note_tokens = load_usage_notes(notes_dir)

    # First read object-index owners to know exactly which modules are already compiled-indexed
    indexed_modules: set[str] = set()
    owner_payloads: list[tuple[str, list[dict]]] = []
    for owner in sorted(index_meta["owners"]):
        if not owner.startswith(("unit/", "retained/")):
            continue
        raw = gzip.decompress((oi / f"{owner}.json.gz").read_bytes())
        data = json.loads(raw)
        decls = data["declarations"]
        owner_payloads.append((owner, decls))
        for row in decls:
            indexed_modules.add(row["module"])

    changed_files = discover_changed_lean_files(
        staging_root, base_ref=base_ref, indexed_modules=indexed_modules, include_removed=True
    )
    if overlay_files:
        changed_files = sorted(set(changed_files) | set(overlay_files))
    overlay_mods = {
        ".".join(p.relative_to(staging_root).with_suffix("").parts) for p in changed_files
    }

    records: list[dict] = []
    seen_fqns: set[str] = set()
    for _, decls in owner_payloads:
        for row in decls:
            mod = row["module"]
            if not mod.startswith(("Qatlib.Concepts.", "Qatlib.Foundations.")):
                continue
            if row["kind"] == "instance":
                continue
            if mod in overlay_mods:
                continue
            fqn = row["fqn"]
            if fqn in seen_fqns:
                continue
            seen_fqns.add(fqn)
            q_cnt, m_cnt, p_cnt = weights.get(mod, (0, 0, 0))
            sig = row.get("type", "") or ""
            note = row.get("note", "") or ""
            bundle = is_bundle_decl(fqn, sig)
            paper_leak = fqn.startswith("Qatlib.Papers.")
            scope_clause = usage_notes.get(fqn, ("", ""))[1]
            records.append({
                "fqn": fqn,
                "module": mod,
                "kind": row["kind"],
                "line": row.get("line") or 0,
                "type": sig,
                "note": note,
                "scope_note": scope_clause,
                "preconditions": detect_preconditions(sig),
                "errata": errata_map.get(fqn, []),
                "q": q_cnt,
                "m": m_cnt,
                "p": p_cnt,
                "carriers": detect_carriers(sig, mod),
                "is_bundle": bundle,
                "paper_leak": paper_leak,
                "is_thin": (q_cnt <= 5 and p_cnt == 0 and not bundle and not paper_leak),
                "source": "metadata",
            })

    overlay_count = 0
    for lf in changed_files:
        if not lf.is_file():
            continue
        for d in parse_lean_file_decls(lf, staging_root):
            mod = d["module"]
            if not mod.startswith(("Qatlib.Concepts.", "Qatlib.Foundations.")):
                continue
            fqn = d["fqn"]
            if fqn in seen_fqns:
                continue
            seen_fqns.add(fqn)
            q_cnt, m_cnt, p_cnt = weights.get(mod, (0, 0, 0))
            sig = d["type"]
            bundle = is_bundle_decl(fqn, sig)
            paper_leak = fqn.startswith("Qatlib.Papers.")
            scope_clause = usage_notes.get(fqn, ("", ""))[1]
            records.append({
                "fqn": fqn,
                "module": mod,
                "kind": d["kind"],
                "line": d["line"],
                "type": sig,
                "note": d["note"],
                "scope_note": scope_clause,
                "preconditions": detect_preconditions(sig),
                "errata": errata_map.get(fqn, []),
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

    domain_count = 0
    if domain_concepts:
        for repo_root, concepts_dir in domain_concepts:
            for lf in sorted(concepts_dir.rglob("*.lean")):
                imps = IMP_RE.findall(lf.read_text(encoding="utf-8", errors="ignore"))
                q_cnt = sum(1 for x in imps if x.startswith("Qatlib."))
                m_cnt = sum(1 for x in imps if x.startswith("Mathlib"))
                p_cnt = sum(1 for x in imps if x.startswith(("Physlib", "QuantumInfo")))
                for d in parse_lean_file_decls(lf, repo_root):
                    fqn = d["fqn"]
                    if fqn in seen_fqns:
                        continue
                    seen_fqns.add(fqn)
                    sig = d["type"]
                    bundle = is_bundle_decl(fqn, sig)
                    records.append({
                        "fqn": fqn,
                        "module": d["module"],
                        "kind": d["kind"],
                        "line": d["line"],
                        "type": sig,
                        "note": d["note"],
                        "scope_note": "",
                        "preconditions": detect_preconditions(sig),
                        "errata": errata_map.get(fqn, []),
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
            scope_note TEXT NOT NULL,
            preconditions TEXT NOT NULL,
            errata TEXT NOT NULL,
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
        CREATE TABLE note_postings (
            term TEXT NOT NULL,
            card_id INTEGER NOT NULL,
            weight REAL NOT NULL,
            domain TEXT NOT NULL
        );
    """)

    rows_sql = []
    postings_sql = []
    note_postings_sql = []
    for idx, rec in enumerate(records, 1):
        fqn = rec["fqn"]
        short = fqn.rsplit(".", 1)[-1]
        rows_sql.append((
            idx, fqn, short, rec["module"], rec["kind"], rec["line"],
            rec["type"], rec["note"], rec["scope_note"],
            json.dumps(rec["preconditions"], ensure_ascii=False),
            json.dumps(rec["errata"], ensure_ascii=False),
            rec["q"], rec["m"], rec["p"],
            json.dumps(rec["carriers"], ensure_ascii=False),
            int(rec["is_bundle"]), int(rec["paper_leak"]), int(rec["is_thin"]),
            rec["source"],
        ))
        lexical, scoped = card_postings(idx, fqn, rec["module"], rec["type"], rec["note"],
                                        usage_notes, gated_note_tokens)
        postings_sql.extend(lexical)
        note_postings_sql.extend(scoped)

    con.executemany(
        "INSERT INTO cards VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)", rows_sql
    )
    con.executemany("INSERT INTO postings VALUES (?,?,?)", postings_sql)
    con.executemany("INSERT INTO note_postings VALUES (?,?,?,?)", note_postings_sql)
    con.execute("CREATE INDEX idx_postings_term ON postings(term)")
    con.execute("CREATE INDEX idx_note_postings_term ON note_postings(term)")
    con.execute("CREATE INDEX idx_cards_fqn ON cards(fqn)")
    con.execute("CREATE INDEX idx_cards_mod ON cards(module)")

    summary = {
        "total_cards": len(records),
        "object_index_code": oi_code,
        "staging_head": _git_head(staging_root),
        "overlay_files": len({r["module"] for r in records if r["source"] == "staging_overlay"}),
        "overlay_decls": overlay_count,
        "domain_decls": domain_count,
        "usage_notes_loaded": len(usage_notes),
        "errata_linked_cards": sum(1 for r in records if r["errata"]),
        "thin_leaves": sum(1 for r in records if r["is_thin"]),
        "bundles": sum(1 for r in records if r["is_bundle"]),
        "elapsed_sec": round(time.monotonic() - t0, 2),
    }
    con.execute("INSERT INTO meta VALUES ('summary', ?)", (json.dumps(summary),))
    # Persist anchor links independently of cards. A declaration can move through
    # a temporary omission while an author splits a module.
    con.execute("INSERT INTO meta VALUES ('errata_by_fqn', ?)", (json.dumps(errata_map),))
    if notes_dir and notes_dir != DEFAULT_NOTES_DIR:
        notes = [usage_notes, {key: sorted(val) for key, val in gated_note_tokens.items()}]
        con.execute("INSERT INTO meta VALUES ('custom_notes', ?)", (json.dumps(notes),))
    con.commit()
    con.close()
    return summary


def update_overlay(
    staging_root: Path,
    db_path: Path,
    *,
    base_ref: str | None = None,
    overlay_files: list[Path] | None = None,
    notes_dir: Path | None = None,
) -> dict:
    """Refresh changed modules in a single transaction, retaining indexed errata."""
    t0 = time.monotonic()
    if not db_path.is_file():
        raise FileNotFoundError(db_path)
    changed_files = discover_changed_lean_files(staging_root, base_ref=base_ref, include_removed=True)
    if overlay_files:
        changed_files = sorted(set(changed_files) | set(overlay_files))
    # Recount even unchanged importers. A leaf split changes their closure
    # without changing their compiled types or lexical postings.
    weights = build_import_graph(staging_root, shared_only=True) if changed_files else {}

    overlay_mods = {
        ".".join(p.relative_to(staging_root).with_suffix("").parts)
        for p in changed_files
        if p.relative_to(staging_root).parts[:2] in (("Qatlib", "Foundations"), ("Qatlib", "Concepts"))
    }
    with closing(sqlite3.connect(str(db_path))) as con, con:
        con.execute("BEGIN IMMEDIATE")
        meta = dict(con.execute("SELECT key, value FROM meta"))
        summary = json.loads(meta["summary"])
        if "errata_by_fqn" in meta:
            anchors = json.loads(meta["errata_by_fqn"])
        else:
            # Upgrade an index exported before the independent anchor map.
            anchors = {name: json.loads(val) for name, val in con.execute(
                "SELECT fqn, errata FROM cards WHERE errata <> '[]'")}
            con.execute("INSERT INTO meta VALUES ('errata_by_fqn', ?)", (json.dumps(anchors),))
        if notes_dir is None and "custom_notes" in meta:
            notes, gated = json.loads(meta["custom_notes"])
        else:
            notes, gated = load_usage_notes(notes_dir or DEFAULT_NOTES_DIR)
            if notes_dir:
                if notes_dir == DEFAULT_NOTES_DIR:
                    con.execute("DELETE FROM meta WHERE key='custom_notes'")
                else:
                    snapshot = [notes, {key: sorted(val) for key, val in gated.items()}]
                    con.execute("INSERT OR REPLACE INTO meta VALUES ('custom_notes', ?)", (json.dumps(snapshot),))
        # One pass over the posting lists for the entire delta. This also
        # handles a move when the new file sorts before the old file.
        con.execute("CREATE TEMP TABLE touched (module TEXT PRIMARY KEY)")
        con.executemany("INSERT INTO touched VALUES (?)", [(mod,) for mod in overlay_mods])
        con.execute("""CREATE TEMP TABLE stale AS
            SELECT id FROM cards WHERE module IN touched AND source IN ('metadata', 'staging_overlay')""")
        if overlay_mods:
            con.execute("DELETE FROM postings WHERE card_id IN stale")
            con.execute("DELETE FROM cards WHERE id IN stale")
        # Notes can change independently of the Lean files. Refresh their small
        # posting list without replacing the underlying metadata declarations.
        con.execute("DELETE FROM note_postings")
        con.execute("UPDATE cards SET scope_note='' WHERE scope_note<>'' AND source IN ('metadata', 'staging_overlay')")
        for name, (_, clause) in notes.items():
            row = con.execute("SELECT id, module, type, note, source FROM cards WHERE fqn=?", (name,)).fetchone()
            if row:
                cid, module, sig, note, source = row
                if clause and not source.startswith("domain:"):
                    con.execute("UPDATE cards SET scope_note=? WHERE id=?", (clause, cid))
                _, scoped = card_postings(cid, name, module, sig, note, notes, gated)
                con.executemany("INSERT INTO note_postings VALUES (?,?,?,?)", scoped)
        previous = con.execute("""
            SELECT DISTINCT module, q, m, p FROM cards WHERE source IN ('metadata', 'staging_overlay')
        """) if changed_files else ()
        changed_costs = []
        for mod, q0, m0, p0 in previous:
            q, m, p = weights.get(mod, (0, 0, 0))
            if (q, m, p) != (q0, m0, p0):
                changed_costs.append((q, m, p, q <= 5 and p == 0, mod))
        con.executemany("""
            UPDATE cards SET q=?, m=?, p=?, is_thin=(? AND NOT is_bundle AND NOT paper_leak)
            WHERE module=? AND source IN ('metadata', 'staging_overlay')
        """, changed_costs)
        added = 0
        for lf in changed_files:
            mod = ".".join(lf.relative_to(staging_root).with_suffix("").parts)
            if mod not in overlay_mods or not lf.is_file():
                continue
            q_cnt, m_cnt, p_cnt = weights.get(mod, (0, 0, 0))
            for decl in parse_lean_file_decls(lf, staging_root):
                fqn = decl["fqn"]
                if con.execute("SELECT 1 FROM cards WHERE fqn = ?", (fqn,)).fetchone():
                    continue
                sig, note = decl["type"], decl["note"]
                bundle = is_bundle_decl(fqn, sig)
                paper_leak = fqn.startswith("Qatlib.Papers.")
                thin = q_cnt <= 5 and p_cnt == 0 and not bundle and not paper_leak
                cursor = con.execute(
                    "INSERT INTO cards VALUES (NULL,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                    (fqn, fqn.rsplit(".", 1)[-1], mod, decl["kind"], decl["line"], sig, note,
                     notes.get(fqn, ("", ""))[1], json.dumps(detect_preconditions(sig), ensure_ascii=False),
                     json.dumps(anchors.get(fqn, []), ensure_ascii=False), q_cnt, m_cnt, p_cnt,
                     json.dumps(detect_carriers(sig, mod), ensure_ascii=False),
                     int(bundle), int(paper_leak), int(thin), "staging_overlay"),
                )
                lexical, scoped = card_postings(cursor.lastrowid, fqn, mod, sig, note, notes, gated)
                con.executemany("INSERT INTO postings VALUES (?,?,?)", lexical)
                con.executemany("INSERT INTO note_postings VALUES (?,?,?,?)", scoped)
                added += 1
        totals = con.execute("""
            SELECT COUNT(*), COUNT(DISTINCT CASE WHEN source='staging_overlay' THEN module END),
                   COUNT(*) FILTER (WHERE source='staging_overlay'),
                   COUNT(*) FILTER (WHERE errata <> '[]'),
                   COUNT(*) FILTER (WHERE is_thin), COUNT(*) FILTER (WHERE is_bundle)
            FROM cards
        """).fetchone()
        summary.update(zip(("total_cards", "overlay_files", "overlay_decls",
                            "errata_linked_cards", "thin_leaves", "bundles"), totals))
        summary.update(staging_head=_git_head(staging_root), usage_notes_loaded=len(notes),
                       elapsed_sec=round(time.monotonic() - t0, 2))
        con.execute("UPDATE meta SET value = ? WHERE key = 'summary'", (json.dumps(summary),))
    return {"overlay_files": len(overlay_mods), "overlay_decls": added,
            "reweighted_modules": len(changed_costs), "elapsed_sec": round(time.monotonic() - t0, 2)}


def hygiene_multiplier(
    q: int, p: int, is_bundle: bool, paper_leak: bool, source: str, *, mode: str = "gentle"
) -> float:
    """Gentle non-destructive hygiene adjustment.

    Never crushes valid mid-depth `Concepts` theorems (`Q = 6..90`), while demoting
    opaque bundles (`g*/clause*/_consumer`) and nudging thin leaves (`Q <= 5, P = 0`)
    ahead of heavier near-ties.
    """
    if mode == "none":
        return 1.0
    if q <= 2 and p == 0:
        mult = 1.12
    elif q <= 5 and p == 0:
        mult = 1.07
    elif q >= 120:
        mult = 0.94
    else:
        mult = 1.0
    if is_bundle:
        mult *= 0.72
    if paper_leak:
        mult *= 0.92
    if source == "staging_overlay":
        mult *= 1.03
    return mult


def _score_view(
    con: sqlite3.Connection,
    n_cards: int,
    q: str,
    raw_toks: set[str],
    *,
    use_notes: bool,
    use_synonyms: bool,
    hygiene_mode: str,
    max_q: int | None,
    carrier: str | None,
    include_bundles: bool,
    kinds: set[str] | None,
    pool_size: int = 200,
) -> list[dict]:
    active_domains = {k for k, pat in SCOPED_TRIGGERS.items() if pat.search(q)} if use_notes else set()
    bump: Counter[int] = Counter()
    covered: Counter[int] = Counter()
    used_note_cids: set[int] = set()
    n_raw = max(1, len(raw_toks))

    has_note_table = bool(
        con.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='note_postings'").fetchone()
    )

    for tok in sorted(raw_toks):
        rows = con.execute("SELECT card_id, weight FROM postings WHERE term = ?", (tok,)).fetchall()
        idf = min(7.5, 1.0 + math.log((n_cards + 1.0) / (1.0 + len(rows)))) if rows else 7.5
        for cid, w in rows:
            bump[cid] += w * idf
            covered[cid] += 1
        if use_notes and has_note_table:
            nrows = con.execute(
                "SELECT card_id, weight, domain FROM note_postings WHERE term = ?", (tok,)
            ).fetchall()
            for cid, w, dom in nrows:
                if not dom or dom in active_domains:
                    bump[cid] += w * idf
                    if abs(w - 3.6) < 1e-6:
                        covered[cid] += 1
                    used_note_cids.add(cid)

    # Gentle secondary synonyms only for domain recall when direct tokens exist
    if use_synonyms:
        seen_syn: set[str] = set()
        for tok in sorted(raw_toks):
            for syn in SECONDARY_SYNONYMS.get(tok, ()):
                if syn in raw_toks or syn in seen_syn:
                    continue
                seen_syn.add(syn)
                rows = con.execute("SELECT card_id, weight FROM postings WHERE term = ?", (syn,)).fetchall()
                if not rows:
                    continue
                idf = min(7.5, 1.0 + math.log((n_cards + 1.0) / (1.0 + len(rows))))
                for cid, w in rows:
                    bump[cid] += 0.22 * w * idf

    exact = con.execute(
        "SELECT id FROM cards WHERE fqn = ? OR short = ?", (q.strip(), q.strip())
    ).fetchall()
    for (cid,) in exact:
        bump[cid] += 100000.0

    if not bump:
        return []

    # Pre-score with query-term coverage multiplier before fetching candidate metadata
    pre_ranked = sorted(
        bump.keys(),
        key=lambda cid: -(bump[cid] * (1.0 + covered[cid] / n_raw)),
    )[:pool_size]

    ph = ",".join("?" * len(pre_ranked))
    # Support backward-compatible schemas if querying an older DB
    cols = {r[1] for r in con.execute("PRAGMA table_info(cards)").fetchall()}
    has_v2 = "scope_note" in cols and "preconditions" in cols and "errata" in cols
    if has_v2:
        sql = (
            "SELECT id, fqn, short, module, kind, line, type, note, scope_note, "
            "preconditions, errata, q, m, p, carriers, is_bundle, paper_leak, is_thin, source "
            f"FROM cards WHERE id IN ({ph})"
        )
    else:
        sql = (
            "SELECT id, fqn, short, module, kind, line, type, note, '', '[]', '[]', "
            "q, m, p, carriers, is_bundle, paper_leak, is_thin, source "
            f"FROM cards WHERE id IN ({ph})"
        )
    card_rows = {r[0]: r for r in con.execute(sql, pre_ranked).fetchall()}

    ranked: list[dict] = []
    for cid in pre_ranked:
        r = card_rows[cid]
        (
            _, fqn, short, mod, kind, line, sig, note, scope_note, preconds_j,
            errata_j, q_cnt, m_cnt, p_cnt, carriers_j, is_b, p_leak, is_th, src,
        ) = r
        if max_q is not None and q_cnt > max_q:
            continue
        if not include_bundles and is_b:
            continue
        if kinds and kind not in kinds:
            continue
        carriers = json.loads(carriers_j)
        if carrier and not any(carrier.lower() in c.lower() for c in carriers):
            continue
        preconds = json.loads(preconds_j) if has_v2 else detect_preconditions(sig)
        errata = json.loads(errata_j)
        base_score = bump[cid] * (1.0 + covered[cid] / n_raw)
        mult = hygiene_multiplier(q_cnt, p_cnt, bool(is_b), bool(p_leak), src, mode=hygiene_mode)
        final_score = base_score * mult

        badges = []
        if is_th:
            badges.append("THIN-LEAF")
        if q_cnt >= 50:
            badges.append(f"HEAVY-Q={q_cnt}")
        if is_b:
            badges.append("OPAQUE-BUNDLE")
        if p_leak:
            badges.append("PAPER-NS-LEAK")
        if src == "staging_overlay":
            badges.append("OVERLAY-SOURCE-PREVIEW")
        elif src != "metadata":
            badges.append(src.upper())
        if cid in used_note_cids:
            badges.append("SCOPED-NOTE")
        if errata:
            badges.append(f"ERRATA={len(errata)}")

        ranked.append({
            "score": round(final_score, 2),
            "fqn": fqn,
            "module": mod,
            "open_hint": suggest_open(fqn),
            "line": line,
            "kind": kind,
            "type": sig,
            "preconditions": preconds,
            "note": note,
            "scope_note": scope_note,
            "errata": errata,
            "weights": {"Q": q_cnt, "M": m_cnt, "P": p_cnt},
            "carriers": carriers,
            "badges": badges,
            "is_thin": bool(is_th),
            "is_bundle": bool(is_b),
            "source": src,
        })

    ranked.sort(key=lambda item: (-item["score"], item["weights"]["Q"], item["fqn"]))
    return ranked


def query_index(
    db_path: Path | str,
    q: str,
    *,
    limit: int = 5,
    max_q: int | None = None,
    carrier: str | None = None,
    include_bundles: bool = True,
    kinds: set[str] | None = None,
    expand: bool = True,
    hygiene_mode: str = "gentle",
) -> list[dict]:
    """Query Call Card index.

    Top 5 come from the scoped + gentle-hygiene primary ranking. When `limit > 5` and
    `expand=True`, additional slots up to `limit` merge distinct top candidates from the
    pure lexical view (dual-view Top-10 recall expansion).
    """
    db_s = str(db_path)
    con = sqlite3.connect(db_s, uri=db_s.startswith("file:"))
    try:
        n_cards = con.execute("SELECT COUNT(*) FROM cards").fetchone()[0]
        raw_toks = tokenize(q)
        primary = _score_view(
            con, n_cards, q, raw_toks,
            use_notes=True, use_synonyms=True, hygiene_mode=hygiene_mode,
            max_q=max_q, carrier=carrier, include_bundles=include_bundles, kinds=kinds,
        )
        if limit <= 5 or not expand:
            out = primary[:limit]
        else:
            # Dual-view expansion: keep primary Top-5 intact, then fill remaining slots
            # with distinct pure-lexical (unscoped, no-hygiene) top hits before primary tail.
            lexical = _score_view(
                con, n_cards, q, raw_toks,
                use_notes=False, use_synonyms=False, hygiene_mode="none",
                max_q=max_q, carrier=carrier, include_bundles=include_bundles, kinds=kinds,
            )
            out = list(primary[:5])
            seen = {item["fqn"] for item in out}
            for item in lexical[:5]:
                if len(out) >= limit:
                    break
                if item["fqn"] not in seen:
                    item = dict(item)
                    item["badges"] = [*item["badges"], "LEXICAL-BACKUP"]
                    out.append(item)
                    seen.add(item["fqn"])
            for item in primary[5:]:
                if len(out) >= limit:
                    break
                if item["fqn"] not in seen:
                    out.append(item)
                    seen.add(item["fqn"])
    finally:
        con.close()

    for idx, item in enumerate(out, 1):
        item["rank"] = idx
    return out


def format_call_card(item: dict) -> str:
    w = item["weights"]
    badges = " ".join(f"[{b}]" for b in item["badges"]) if item["badges"] else "[STANDARD]"
    carriers = ", ".join(item["carriers"]) if item["carriers"] else "—"
    preconds = ", ".join(item.get("preconditions") or []) or "—"
    open_s = f"  open : {item['open_hint']}" if item.get("open_hint") else ""
    lines = [
        f"#{item['rank']} {item['fqn']} ({item['kind']})  score={item['score']}  {badges}",
        f"    import   : {item['module']}  (L{item['line']}){open_s}  weights=(Q={w['Q']}, M={w['M']}, P={w['P']})",
        f"    carrier  : {carriers}",
        f"    preconds : {preconds}",
        f"    type     : {item['type']}",
    ]
    if item.get("note"):
        lines.append(f"    note     : {item['note'][:240]}")
    if item.get("scope_note"):
        lines.append(f"    scope    : {item['scope_note'][:240]}")
    for err in item.get("errata") or []:
        lines.append(
            f"    errata   : [{err['paper']}:{err['id']} {err['classification']}] "
            f"{err['locator']} — {err['summary']}"
        )
    return "\n".join(lines)


_LEAN_PATH = re.compile(r"[^\W\d][\w'?!]*(?:\.[^\W\d][\w'?!]*)*")


def lean_check_source(hits: list[dict]) -> str:
    """Check the selected names against a built checkout, without trusting parsed signatures."""
    if not hits:
        raise ValueError("Cannot check an empty result")
    pairs = []
    for hit in hits:
        mod, fqn = hit["module"], hit["fqn"]
        # The card database can include arbitrary source previews and free text.
        # Only dotted identifiers may be emitted in a Lean command.
        for name in (mod, fqn):
            if not _LEAN_PATH.fullmatch(name):
                raise ValueError(f"Expected an unquoted Lean name, got {name!r}")
        pairs.append((mod, fqn))
    imports = sorted({module for module, _ in pairs} | {"Lean"})
    lines = [f"import {m}" for m in imports]
    lines += ["", "-- Display the elaborated types, including section variables.",
              "set_option autoImplicit false", "set_option pp.fullNames true", ""]
    lines += [f"#check @{name}" for _, name in pairs]
    lines += ["", "open Lean in", "#eval show CoreM Unit from do", "  let env ← getEnv",
              "  for (m, n) in ["]
    lines.append(",\n".join(f'    ("{m}", "{n}")' for m, n in pairs) + "] do")
    lines.append('''    let some idx := env.getModuleIdx? m.toName | throwError "missing module {m}"
    let name := n.toName
    unless env.getModuleIdxFor? name == some idx do
      throwError "declaration {n} does not belong to {m}"
    for ax in ← collectAxioms name do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "unexpected axiom {ax} for {n}"
    IO.println s!"RESOLVED {m} {name}"''')
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Unified 7-field Call Card + Scoped retriever")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_exp = sub.add_parser("export", help="Build fast local Call Card SQLite index")
    p_exp.add_argument("--staging-root", type=Path, required=True)
    p_exp.add_argument("--metadata-root", type=Path, required=True)
    p_exp.add_argument("--out", type=Path, required=True)
    p_exp.add_argument("--base-ref", type=str, default=None)
    p_exp.add_argument("--expected-commit", type=str, default=None)
    p_exp.add_argument("--strict-pin", action="store_true")
    p_exp.add_argument("--notes-dir", type=Path, default=None)
    p_exp.add_argument("--domain-concepts", action="append", default=[],
                       help="Optional repo_root:concepts_subdir pair for cross-repo concept view")

    p_upd = sub.add_parser("update", help="Incrementally overlay changed Staging .lean files")
    p_upd.add_argument("--staging-root", type=Path, required=True)
    p_upd.add_argument("--db", type=Path, required=True)
    p_upd.add_argument("--base-ref", type=str, default=None)
    p_upd.add_argument("--notes-dir", type=Path, default=None)

    p_q = sub.add_parser("query", help="Query Call Card index")
    p_q.add_argument("--db", type=Path, required=True)
    p_q.add_argument("--limit", type=int, default=5)
    p_q.add_argument("--all", action="store_true", help="Expand to Top-10 dual-view results")
    p_q.add_argument("--max-q", type=int, default=None)
    p_q.add_argument("--carrier", type=str, default=None)
    p_q.add_argument("--no-bundles", action="store_true")
    p_q.add_argument("--hygiene", choices=("gentle", "none"), default="gentle")
    p_q.add_argument("--json", action="store_true")
    p_q.add_argument("--lean-check", type=Path, metavar="FILE",
                     help="Write a fresh Lean consumer to show full types and check owners and axioms")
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
            expected_commit=args.expected_commit,
            strict_pin=args.strict_pin,
            notes_dir=args.notes_dir,
            domain_concepts=doms or None,
        )
        print(json.dumps(summary, indent=2))
        return 0

    if args.cmd == "update":
        summary = update_overlay(args.staging_root, args.db, base_ref=args.base_ref, notes_dir=args.notes_dir)
        print(json.dumps(summary, indent=2))
        return 0

    limit = max(args.limit, 10) if args.all else args.limit
    hits = query_index(
        args.db,
        args.text,
        limit=limit,
        max_q=args.max_q,
        carrier=args.carrier,
        include_bundles=not args.no_bundles,
        hygiene_mode=args.hygiene,
    )
    if args.lean_check:
        try:
            text = lean_check_source(hits)
            with args.lean_check.open("x", encoding="utf-8") as out:
                out.write(text)
        except (OSError, ValueError) as exc:
            parser.error(str(exc))
    if args.json:
        print(json.dumps(hits, indent=2, ensure_ascii=False))
    else:
        for item in hits:
            print(format_call_card(item))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
