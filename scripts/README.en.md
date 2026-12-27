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

## Find declarations and check their full Lean types

Start at a Qatlib mathematical release tag. Set `metadata` to the root of the matching
[Metadata](https://github.com/quantum-atlas-ai/qatlib-metadata) checkout with the same tag
and `tmp` to a temporary directory. The Python commands need only the standard library.

~~~bash
cards="$tmp/cards.sqlite"
python3 -B scripts/staging_call_card.py export --staging-root . \
  --metadata-root "$metadata" --expected-commit "$(git rev-parse HEAD)" \
  --strict-pin --out "$cards"
~~~

Read `index_code` and `index_kind` in the export summary. A matching compiled object
index (`objects`) includes definitions and source lines. If that optional index is absent
or belongs to an earlier release, `theorems` uses the paired v4 proof inventory in
Foundations and Concepts. It checks shard hashes and uses the recorded module and full
type for each theorem. A missing source line is left blank. The optional companion's
revision, if skipped, appears as `ignored_object_index_code`.

In a Metadata checkout, `--strict-pin` requires clean tracked files under `metadata/`.
For an unpacked archive, verify its origin separately. The manifest pin and shard
hashes cannot identify a complete inventory copied from a different archive.

Run `update` after local edits. It compares with the original source commit, including
moves, committed edits and reversions. Use `--base-ref` at export if the equivalent
source commit has a different local Git identity. A `source_match` value of
`explicit-mapping` means the public commit is unavailable locally and the caller must
verify the mapping independently. Export again when changing the base
or upgrading an old index. For the Lean check, use a checkout with built dependencies
and a fresh file name. The CLI treats dotted identifiers, `#check NAME` and
`--exact` queries as exact names. Search the paper library for declarations in Papers.

~~~bash
python3 -B scripts/staging_call_card.py update --staging-root . --db "$cards"
python3 -B scripts/staging_call_card.py query --db "$cards" --limit 3 \
  --lean-check "$tmp/Check.lean" "expected cost of copies at stopping time"
lake --no-build lean "$tmp/Check.lean"
~~~

A card marked `OVERLAY-SOURCE-PREVIEW` can omit section variables. The query writes
a Lean consumer for the selected names. A successful Lean run prints the elaborated
types and one `RESOLVED` line per result after checking the owning modules and transitive
axioms. Compare the assumptions and conclusions with your use case. For example, try
`"Hoeffding sample complexity"` or `"estimate expectation independent shots gate budget"`.

## Paper library and findings

The [paper library](https://quantum-atlas-ai.github.io/qatlib/en/papers.html) identifies a record by its repository and Paper ID. Editions, claims, proof coverage and findings remain distinct across libraries. [Dependencies and builds](https://quantum-atlas-ai.github.io/qatlib/en/papers.html?tab=build) shows Lake pins and cache measurements for specific CI jobs. Citations add no Lake dependencies. Reading uses pinned JSON. Readers can run the module commands in the indicated checkout.

Record [findings](https://quantum-atlas-ai.github.io/qatlib/en/papers.html?tab=errata) in `errata` in `metadata/papers/<PaperId>.json`. Use `qatlib-metadata` for the core and each domain repository for its own papers. Follow the owning repository’s v4 validation and generation process. Preserve stable `eNNN` keys, edition, location, evidence URLs, assessment basis and affected claims. Record verified propagation, source repairs and Lean evidence separately. Distinguish `confirmed` from `documented` and `no_defect`. Gaps in coverage, build failures and unreviewed reports do not establish a source error. Each paper’s report link prepares an issue in the owning repository for review.

### How the browser follows releases

The [module tree](https://quantum-atlas-ai.github.io/qatlib/en/units.html) follows the shared layers, topics, units and module paths. Search for a fully qualified Lean name to load its declaration shard. In the [paper library](https://quantum-atlas-ai.github.io/qatlib/en/papers.html) select a repository, then a paper and its findings or declarations. The Quantum Algorithm Zoo grouping refers to the indexed edition of the bibliography. A new or changed source edition stays under review until reconciled.

Each domain publishes independent stable tags in the form `vYYYY.M.N`. Pages checks registered repositories at 17 minutes past each hour, on deployment and on manual dispatch. It compares numeric components, resolves annotated tags to commits and keeps each repository's own Qatlib and Metadata pair. A broken or moved tag fails the refresh and leaves the last deployed site available. With unchanged releases a scheduled check skips deployment.

To register a new library, include its bilingual name and first verified snapshot in `scripts/site/paper-sources.json`. For an offline inspection use Python 3.11+, a checkout with the tag and the library's matching Qatlib pairing receipt. Use `--refresh-source Qatlib` with a Metadata checkout for the core.

```sh
python3 scripts/build_live_portal.py --refresh-source QatlibQuantumCircuits \
  --checkout ../QatlibQuantumCircuits --tag v2026.12.1 --pairing metadata-pairing.json
python3 scripts/test_live_portal.py
python3 scripts/test_refresh_paper_sources.py
```

### Paper transfers and historical links

The [transfer directory](https://quantum-atlas-ai.github.io/qatlib/en/papers.html?repo=Qatlib&group=domain) reads each receiving library at its published tag. Historical paper URLs retain their language and point to the corresponding claim, theorem or finding when an anchor changed. Paper pages link to the archived review and to proofs supplied by other libraries.

Record transfers in `scripts/site/paper-transfers.json` by original Paper ID. Include the target library and Paper ID, source and archive digests, and any anchor changes. Keep the original routes active until the core changes. Publish receiving tags first, then the new core pair. Pages verifies target records, archives and finding keys before switching routes together. Consult `paperTransfers` in `site-release.json` for the number of active transfers.
