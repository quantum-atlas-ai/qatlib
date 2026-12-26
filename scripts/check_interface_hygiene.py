#!/usr/bin/env python3
"""Lightweight interface hygiene and dependency-budget checker for Qatlib modules.

Checks changed or explicitly selected Lean modules under `Qatlib/` for:
  1. Exact transitive import weights `(Q, M, P)` (Qatlib, Mathlib, Physlib/QuantumInfo).
  2. Strict layer discipline: `Qatlib.Foundations.*` must not import `Qatlib.Concepts.*`
     or `Qatlib.Papers.*` (directly or transitively); `Qatlib.Concepts.*` must not
     import `Qatlib.Papers.*`.
  3. Opaque bundle / paper-namespace leak guard on public declarations in
     `Foundations` and `Concepts`.
  4. Configurable thin-leaf dependency budget reporting (default soft thresholds:
     `Foundations` `Q <= 5, P = 0`; `Concepts` `Q <= 15`).
  5. Optional incremental build timing via `qatlib-env run -- lake build`.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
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


def module_of_path(path: Path, repo_root: Path) -> str:
    return ".".join(path.resolve().relative_to(repo_root.resolve()).with_suffix("").parts)


def scan_direct_imports(repo_root: Path) -> dict[str, list[str]]:
    direct: dict[str, list[str]] = {}
    qdir = repo_root / "Qatlib"
    if not qdir.is_dir():
        return direct
    for p in qdir.rglob("*.lean"):
        mod = ".".join(p.relative_to(repo_root).with_suffix("").parts)
        direct[mod] = IMP_RE.findall(p.read_text(encoding="utf-8", errors="ignore"))
    return direct


def transitive_closure(mod: str, direct: dict[str, list[str]], repo_root: Path | None = None) -> dict:
    seen_q: set[str] = set()
    seen_m: set[str] = set()
    seen_p: set[str] = set()
    stack = [mod]
    visited = {mod}
    while stack:
        cur = stack.pop()
        if cur not in direct and repo_root is not None and cur.startswith("Qatlib."):
            p = repo_root / Path(*cur.split(".")).with_suffix(".lean")
            direct[cur] = IMP_RE.findall(p.read_text(encoding="utf-8", errors="ignore")) if p.is_file() else []
        for imp in direct.get(cur, ()):
            if imp.startswith("Qatlib."):
                seen_q.add(imp)
                if imp not in visited:
                    visited.add(imp)
                    stack.append(imp)
            elif imp.startswith("Mathlib"):
                seen_m.add(imp)
            elif imp.startswith(("Physlib", "QuantumInfo")):
                seen_p.add(imp)
    return {
        "Q": len(seen_q),
        "M": len(seen_m),
        "P": len(seen_p),
        "qatlib_imports": sorted(seen_q),
        "physlib_imports": sorted(seen_p),
    }


def extract_public_decls(lean_path: Path) -> list[dict]:
    """Extract public declaration names, kinds, lines, and untruncated signatures."""
    lines = lean_path.read_text(encoding="utf-8", errors="ignore").splitlines()
    ns_stack: list[str] = []
    decls: list[dict] = []
    i = 0
    n = len(lines)
    while i < n:
        line = lines[i]
        stripped = line.strip()
        m_ns = NS_RE.match(line)
        if m_ns:
            ns_stack.append(m_ns.group(1))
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
            i += 1
            continue
        if stripped.startswith(("private ", "local ")):
            i += 1
            continue
        m_decl = DECL_HEAD_RE.match(line)
        if m_decl:
            kind, raw_name = m_decl.group(1), m_decl.group(2)
            start_line = i + 1
            sig = _read_signature(lines, i, m_decl.end(), kind)
            fqn = ".".join([*ns_stack, raw_name]) if ns_stack else raw_name
            decls.append({
                "fqn": fqn,
                "short": raw_name,
                "kind": "theorem" if kind == "lemma" else kind,
                "line": start_line,
                "type": sig,
            })
        i += 1
    return decls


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
            if text[i:i + 3] == "let" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_")) and (
                i + 3 == n or not (text[i + 3].isalnum() or text[i + 3] == "_")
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
                if text[i:i + 5] == "where" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_")) and (
                    i + 5 == n or not (text[i + 5].isalnum() or text[i + 5] == "_")
                ):
                    return text[:i].strip(), True
        i += 1
    return text.strip(), False


def _read_signature(lines: list[str], start_idx: int, col_offset: int, kind: str) -> str:
    parts = [lines[start_idx][col_offset:]]
    j = start_idx + 1
    n = len(lines)
    while j < n and j < start_idx + 45:
        joined = " ".join(p.strip() for p in parts if p.strip())
        sig, done = _split_top_level_def_body(joined, kind)
        if done:
            return sig
        nxt = lines[j]
        if not nxt.strip():
            break
        if DECL_HEAD_RE.match(nxt) or nxt.strip().startswith("/--"):
            break
        parts.append(nxt)
        j += 1
    joined = " ".join(p.strip() for p in parts if p.strip())
    sig, _ = _split_top_level_def_body(joined, kind)
    return sig


def discover_changed_files(repo_root: Path, base_ref: str | None) -> list[Path]:
    files: set[Path] = set()
    cmds = []
    if base_ref:
        cmds.append(["git", "-C", str(repo_root), "diff", "--name-only", base_ref, "--", "Qatlib/"])
    cmds.append(["git", "-C", str(repo_root), "diff", "--name-only", "--", "Qatlib/"])
    cmds.append(["git", "-C", str(repo_root), "ls-files", "--others", "--exclude-standard", "--", "Qatlib/"])
    for cmd in cmds:
        proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
        if proc.returncode == 0:
            for rel in proc.stdout.splitlines():
                if rel.endswith(".lean"):
                    p = repo_root / rel
                    if p.is_file():
                        files.add(p)
    return sorted(files)


def audit_modules(
    repo_root: Path,
    files: list[Path],
    *,
    max_foundations_q: int = 5,
    max_concepts_q: int = 15,
    enforce_budget: bool = False,
    time_build: bool = False,
) -> dict:
    direct: dict[str, list[str]] = scan_direct_imports(repo_root) if len(files) > 50 else {}
    results = []
    errors: list[str] = []
    warnings: list[str] = []

    for f in files:
        mod = module_of_path(f, repo_root)
        # Ensure current file's direct imports are fresh
        direct[mod] = IMP_RE.findall(f.read_text(encoding="utf-8", errors="ignore"))
        cl = transitive_closure(mod, direct, repo_root)
        q_imps = cl["qatlib_imports"]
        layer = (
            "Foundations" if mod.startswith("Qatlib.Foundations.")
            else "Concepts" if mod.startswith("Qatlib.Concepts.")
            else "Papers" if mod.startswith("Qatlib.Papers.")
            else "Other"
        )

        mod_errors: list[str] = []
        mod_warnings: list[str] = []

        # 1. Layer discipline
        if layer == "Foundations":
            upward = [m for m in q_imps if m.startswith(("Qatlib.Concepts.", "Qatlib.Papers."))]
            if upward:
                mod_errors.append(f"Foundations upward import violation ({len(upward)}): {upward[:5]}")
        elif layer == "Concepts":
            upward = [m for m in q_imps if m.startswith("Qatlib.Papers.")]
            if upward:
                mod_errors.append(f"Concepts imports Papers violation ({len(upward)}): {upward[:5]}")

        # 2. Public declaration hygiene (Foundations & Concepts)
        decls = extract_public_decls(f)
        opaque_bundles: list[str] = []
        paper_leaks: list[str] = []
        if layer in ("Foundations", "Concepts"):
            for d in decls:
                if BUNDLE_NAME_RE.search(d["short"]):
                    opaque_bundles.append(f"{d['fqn']} (L{d['line']})")
                if d["fqn"].startswith("Qatlib.Papers."):
                    paper_leaks.append(f"{d['fqn']} (L{d['line']})")
            if opaque_bundles:
                mod_errors.append(f"Opaque bundle declaration(s): {opaque_bundles[:5]}")
            if paper_leaks:
                mod_warnings.append(f"Paper namespace leak in {layer}: {paper_leaks[:5]}")

        # 3. Thin-leaf dependency budget
        if layer == "Foundations":
            if cl["Q"] > max_foundations_q:
                msg = f"Foundations Q={cl['Q']} exceeds soft budget {max_foundations_q}"
                (mod_errors if enforce_budget else mod_warnings).append(msg)
            if cl["P"] > 0:
                msg = f"Foundations pulls Physlib/QuantumInfo (P={cl['P']})"
                (mod_errors if enforce_budget else mod_warnings).append(msg)
        elif layer == "Concepts":
            if cl["Q"] > max_concepts_q:
                msg = f"Concepts Q={cl['Q']} exceeds soft budget {max_concepts_q}"
                (mod_errors if enforce_budget else mod_warnings).append(msg)

        # 4. Optional incremental build timing
        build_sec = None
        if time_build:
            t0 = time.monotonic()
            proc = subprocess.run(
                ["qatlib-env", "run", "--", "lake", "build", mod],
                cwd=str(repo_root),
                capture_output=True,
                text=True,
                check=False,
            )
            build_sec = round(time.monotonic() - t0, 2)
            if proc.returncode != 0:
                mod_errors.append(f"lake build {mod} failed (exit {proc.returncode})")

        errors.extend(f"{mod}: {e}" for e in mod_errors)
        warnings.extend(f"{mod}: {w}" for w in mod_warnings)
        results.append({
            "module": mod,
            "file": str(f.resolve().relative_to(repo_root.resolve())),
            "layer": layer,
            "weights": {"Q": cl["Q"], "M": cl["M"], "P": cl["P"]},
            "public_decls": len(decls),
            "opaque_bundles": opaque_bundles,
            "paper_leaks": paper_leaks,
            "build_sec": build_sec,
            "errors": mod_errors,
            "warnings": mod_warnings,
        })

    return {
        "checked_modules": len(results),
        "passed": len(errors) == 0,
        "error_count": len(errors),
        "warning_count": len(warnings),
        "errors": errors,
        "warnings": warnings,
        "modules": results,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, default=Path("."))
    parser.add_argument("--base-ref", type=str, default=None,
                        help="Git base ref to discover changed Qatlib/*.lean files")
    parser.add_argument("--files", type=Path, nargs="*", default=[],
                        help="Explicit Lean file paths (relative to repo-root or absolute)")
    parser.add_argument("--all-shared", action="store_true",
                        help="Audit all Foundations and Concepts modules")
    parser.add_argument("--max-foundations-q", type=int, default=5)
    parser.add_argument("--max-concepts-q", type=int, default=15)
    parser.add_argument("--enforce-budget", action="store_true",
                        help="Treat soft (Q, P) budget breaches as hard errors")
    parser.add_argument("--time-build", action="store_true",
                        help="Time `qatlib-env run -- lake build <Module>` for each module")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args(argv)

    root = args.repo_root.resolve()
    files: list[Path] = []
    if args.files:
        for fp in args.files:
            p = fp if fp.is_absolute() else (root / fp)
            if p.is_file():
                files.append(p)
    elif args.all_shared:
        for sub in ("Foundations", "Concepts"):
            d = root / "Qatlib" / sub
            if d.is_dir():
                files.extend(sorted(d.rglob("*.lean")))
    else:
        files = discover_changed_files(root, args.base_ref)

    report = audit_modules(
        root,
        files,
        max_foundations_q=args.max_foundations_q,
        max_concepts_q=args.max_concepts_q,
        enforce_budget=args.enforce_budget,
        time_build=args.time_build,
    )
    if args.json:
        print(json.dumps(report, indent=2, ensure_ascii=False))
    else:
        print(
            f"Interface Hygiene Audit: {report['checked_modules']} module(s), "
            f"{report['error_count']} error(s), {report['warning_count']} warning(s)"
        )
        for m in report["modules"]:
            w = m["weights"]
            status = "FAIL" if m["errors"] else ("WARN" if m["warnings"] else "PASS")
            extra = f" build={m['build_sec']}s" if m["build_sec"] is not None else ""
            print(
                f"  [{status}] {m['module']}  "
                f"(Q={w['Q']}, M={w['M']}, P={w['P']}, decls={m['public_decls']}{extra})"
            )
            for e in m["errors"]:
                print(f"      ERROR: {e}")
            for warn in m["warnings"]:
                print(f"      WARN : {warn}")
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
