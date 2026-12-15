# Qatlib Scripts


Production Pages uses build_live_portal.py to generate only page shells and routes, reading the pinned Metadata tag dynamically. DocGen, legacy API snapshots, and dependency graph tools are optional standalone tools, not release gates.

> 🌐 [中文版](./README.md)

This directory contains the Lean maintenance and verification executables registered in [`lakefile.toml`](../lakefile.toml), along with the documentation portal builder:

- **`QatlibCache.lean`** · At the Qatlib repository root, `lake exe cache get` runs the Mathlib cache client and then prepares Physlib and Qatlib artifacts for `lake build`. Use `lake exe mathlib/cache get` for Mathlib alone. Requests with arguments go directly to Mathlib. A subsequent build can still compile missing outputs from source.
- **`get_cache.lean`** (`lake exe get_cache`):
  Fetches three-tier precompiled build caches for upstream `Mathlib`, `Physlib`, and `Qatlib` as configured in [`lake-cache.toml`](../lake-cache.toml).
  See [targeted cache and source modes](../docs/getting-started.en.md#first-build) for `--plan`, `--only` and `--source`.
- **`lint.lean`** (`lake lint` or `lake exe lint`, configured as `lintDriver = "lint"`):
  Read-only static source, style, import, fidelity, and bibliography linter:
  1. **Source & Style Check**: Verifies Apache-2.0 copyright headers, allowed top-level `Qatlib/` directories (`Foundations`, `Concepts`, `Papers`), strict `UpperCamelCase` directory and file names, zero case-insensitive path collisions (`ERR_CASE`), Unix `\n` line endings, no trailing whitespace, no space before semicolons, and no forbidden debug `set_option` commands.
  2. **Module Tree & Layer Check**: Verifies that `Qatlib.lean` imports all modules under `Qatlib/` in sorted order, no bare `import Mathlib` exists, every `import Qatlib.*` statement resolves to an existing source file, and dependencies strictly follow `Foundations ← Concepts ← Papers` (reverse imports report `ERR_LAY`).
- **`audit.lean`** (`lake exe audit`):
  Kernel-level `.olean` environment soundness and axiom auditor. After building `Qatlib`, it loads the full module inventory into the Lean 4 kernel and verifies via `Lean.collectAxioms` (transitive axiom closure) that every public and private declaration in `Qatlib` is `sorry`-free (`0 sorryAx`), avoids unverified evaluation (`Lean.ofReduceBool` / `native_decide`), and depends exclusively on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). CI always performs this full audit rather than trusting an incremental identity.
  Historical `verification/` sources are not a Lake library target and public paper intake does not require a per-paper consumer.
- **build_live_portal.py**: the production GitHub Pages entry point. It verifies the pinned Metadata release and four small indexes, counts source paths from Git, and emits bilingual page shells and stable routes. Paper and Unit records are loaded directly from public Metadata by the browser. Every generated internal link is checked without running Lean or DocGen.

  Rehearse with a verified release receipt:

      python3 scripts/build_live_portal.py --repo-root . --out-dir _site --pairing metadata-pairing.json

- **test_live_portal.py**: pairing, source-path inventory, page-link and browser-data entry contracts.
- **test_build_contracts.py**: independent checks for Lean Build, compiled artifacts and required-check routing, with no documentation snapshot dependency.

The former build_site.py full static generator, build_docs.sh, docs_cache.py and dependency graph exporter are optional standalone legacy tools. None participates in production Pages, Build or Lint gates; the research portal neither uploads nor restores DocGen HTML snapshots.
