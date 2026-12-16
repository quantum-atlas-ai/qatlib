# Contributing to Qatlib

> 🌐 [中文版](./CONTRIBUTING.md)

Issues and pull requests are welcome. For large additions or changes to core definitions, please open an issue first to discuss the design.

## Setting Up Your Environment

1. Install [Lean 4 (`elan`)](https://lean-lang.org/lean4/doc/quickstart.html).
2. Clone the repository and fetch prebuilt caches:

```bash
git clone https://github.com/quantum-atlas-ai/qatlib.git
cd qatlib

# Fetch prebuilt upstream (Mathlib / Physlib) and Qatlib caches (recommended)
lake exe get_cache
```

3. Build the module you are working on:

```bash
lake build Qatlib.Foundations.Information.Channels.ChannelTheory.ChoiKraus
```

## Integration and releases

In the separate private staging repository, maintainers may push internal changes directly to `main` by fast-forward or merge an internal pull request without waiting for its staging CI. The public repository still requires a protected pull request. External contributions retain their review process.

During development, check affected modules and consumers and reuse verified build outputs. Group related fixes in one push when practical. If staging fails, fix it in a follow-up commit and keep the last working release available.

For a release, pin one commit and its Git tree. Run the applicable build, lint, axiom audit, metadata and cache checks together. Only the exact tree that passes these checks is eligible for public release. Keep development caches separate from signed release artifacts. If the candidate changes, revalidate the affected results.

## Maintainer candidate cache verification

To generate an exact cache for a `next/*` branch that has not yet reached `main`, manually run the `Build` workflow on `main` with both `candidate_ref` and a 40-character hexadecimal `candidate_sha`. Build uses the workflow code from `main`, verifies that the same-repository branch resolves to that SHA, checks out the exact commit, and runs the existing compilation and `lake exe audit` audit.

The Cache workflow accepts only successful Build runs from same-repository `main`. Before publication it validates the producer workflow SHA, actual target SHA/tree, input-tree digest, and outputs digest; a missing `LAKE_CACHE_KEY` fails strictly. All three mapping objects are PUT, GET, and byte-compared.

<a id="paper-intake"></a>

## Contribute a paper

Choose a paper by arXiv ID, DOI or title, or draw one from the bundled pool. The [paper contribution skill](.agents/skills/qatlib-public-paper-intake/SKILL.md) covers public duplicate checks, fixing the source edition, writing a Lean theorem in the public `Qatlib` module tree, preparing an external Metadata proposal, and opening a PR from your fork to `quantum-atlas-ai/qatlib` on `main`.

```sh
skill=.agents/skills/qatlib-public-paper-intake
python3 "$skill/scripts/choose_paper.py" --metadata-root ../qatlib-metadata-paired --paper 'quant-ph/0005055v1'
python3 "$skill/scripts/choose_paper.py" --metadata-root ../qatlib-metadata-paired --seed my-draw > ../paper-draw.json
python3 "$skill/scripts/choose_paper.py" --metadata-root ../qatlib-metadata-paired --replay ../paper-draw.json
```

The draw records the public commit, seed and candidate-pool digest. Inspect the linked modules, bibliography and open PRs for the same result. Include the fixed source URL, SHA-256, theorem or page, exact Lean declaration FQNs, tested commit and validation results in your PR; Metadata is prepared separately from the Lean change.

## Coding & Formalization Conventions

- **Module placement (one-way dependency `Foundations ← Concepts ← Papers`)**:
  - General operator analysis, quantum channels, measurements, and execution semantics belong in `Qatlib/Foundations/` (must not import `Concepts` or `Papers`).
  - Reusable algorithmic primitives and lower-bound techniques (block-encoding, QSVT/QSP, amplitude amplification, quantum walks, adversary bounds) belong in `Qatlib/Concepts/` (must not import `Papers`).
  - Formalizations of specific research papers belong in `Qatlib/Papers/`.
- **Minimal imports**: Import only the specific modules needed by each file; do not `import Qatlib` inside library modules.
- **Documentation**: Include a module docstring (`/-! ... -/`) at the top of each `.lean` file and docstrings (`/-- ... -/`) on public definitions and main theorems.
- **Complete, warning-free proofs**: Pull requests must compile cleanly under `--wfail` (`autoImplicit = false`) without `sorry`, `admit`, `native_decide`, `debug.skipKernelTC`, custom `axiom` declarations (only Lean's standard axioms `propext`, `Quot.sound`, `Classical.choice` are permitted), or file-level `set_option warningAsError false`.
- **Statement fidelity**: Formalizations in `Qatlib/Papers/` must faithfully capture implicit mathematical hypotheses from the source paper (e.g., Euclidean $\ell_2$ state norms, normalized probability laws, and query/gate budgets genuinely tied to circuit execution) rather than unconstrained record fields, and must never name unproved `Prop` definitions after proved theorems (any unproved specification or open conjecture must carry a `_statement` / `Spec` suffix and an explicit docstring banner).
- **Third-party attribution**: If any code is adapted or ported from an external project or repository, preserve original copyright notices, record the upstream repository URL, commit SHA, and license in both root `NOTICE` and the file header, and note it in the PR description.

## Pre-PR Checks

```bash
# 1. Build the modified module(s) with warnings as errors
lake --wfail build <YourModule>

# 2. Run static style/import checks, semantic fidelity checks, and kernel axiom verification
lake lint
lake exe audit
```

## License

By contributing to `Qatlib`, you agree that your contributions will be licensed under the [Apache License 2.0](./LICENSE).
