---
name: qatlib-public-paper-intake
description: Contribute a source-scoped quantum-paper result to public Qatlib. Use for a supplied paper or a reproducible arXiv draw, public coverage lookup, a Lean proof and importing consumer, and a requested pull request from a contributor fork.
---

# Contribute a paper to Qatlib

Use a public checkout of `quantum-atlas-ai/qatlib`. The helpers use Python 3.11+ and Git; install the shared Metadata package from the exact paired checkout. Submission also uses an authenticated GitHub CLI and Git HTTPS credentials. Read `CONTRIBUTING.en.md` or `CONTRIBUTING.md` in the selected checkout. [Public contribution guide](https://github.com/quantum-atlas-ai/qatlib/blob/main/CONTRIBUTING.en.md) In the commands below, run from the checkout root and set `skill=.agents/skills/qatlib-public-paper-intake`. An extracted copy can set `skill` to its own absolute directory.

## Select and check the paper

For a supplied PDF, read its title page and use the arXiv work, DOI or title to look it up. Start from a released Qatlib commit on `main`. Record its full SHA, `lean-toolchain` and `lake-manifest.json`. Find the [Metadata release](https://github.com/quantum-atlas-ai/qatlib-metadata/releases) tagged `qatlib-<that-public-commit>` and check both commits against its `metadata-pairing.json`. Use a clean Metadata checkout at this tag. The reader verifies the tag and manifest pin. Keep draw receipts and source files outside the checkout.

The selector defaults to `HEAD`. If your checkout includes later portal changes, pass `--revision <paired Qatlib SHA>` for a lookup or a new draw. Use the `revision` field in [the portal manifest](https://quantum-atlas-ai.github.io/qatlib/site-release.json). Draw replay uses the revision in the saved receipt.

```sh
# A supplied arXiv work or edition, DOI, public catalog key or title
python3 "$skill/scripts/choose_paper.py" --metadata-root ../qatlib-metadata-paired --paper 'quant-ph/0005055v1'

# A new draw, then replay using its public commit, seed and exclusions
python3 "$skill/scripts/choose_paper.py" --metadata-root ../qatlib-metadata-paired > ../paper-draw.json
python3 "$skill/scripts/choose_paper.py" --metadata-root ../qatlib-metadata-paired --replay ../paper-draw.json
```

A draw uses a read-only pool of 10,000 public arXiv work identifiers. It omits works already in the committed public paper catalog and any IDs supplied with `--exclude FILE`. `--seed TEXT` selects a specific draw. `--pool FILE` accepts an alternative UTF-8 list with one ID per line. Keep that file for replay. The receipt includes the pool and eligible-set digests. Replay requires the recorded commit in the checkout. A drawn work URL still needs an edition.

Inspect the selector's catalog entries, source-module mentions and bibliography match. Search alternate titles, DOI and arXiv identity separately if the paper changed names. Inspect the relevant Lean statements under `Qatlib/Papers`, and search `Qatlib/Foundations`, `Qatlib/Concepts` and `docs/references.bib` for reusable results. Some paper directories have no catalog entry. A source citation may refer to background work. For a bibliography-only hit, inspect the surrounding BibTeX entry and its associated paper keys, DOI and eprint, then look up the other identifiers. For example, `git grep -in -B 14 -A 14 -F 10.1090/conm/305/05215 HEAD -- docs/references.bib` leads to the arXiv identity of the amplitude-estimation paper. Check open public contributions by identifier, author/title and module key. This query searches the public PR text.

```sh
gh pr list --repo quantum-atlas-ai/qatlib --state open \
  --search '"quant-ph/0005055" in:title,body' --json number,title,url
```

For a partial formalization, identify the precise new obligation and coordinate overlapping files. If a random candidate is fully covered or its fixed source is inaccessible, record the reason and draw again with its canonical work ID in `--exclude` and the original `--seed`. Preserve a user-specified paper when reporting a duplicate or access limitation.

## Work on an assigned statement

When a planner has opened a draft PR, use its pinned Qatlib version, source locator and Lean statements. Fill the assigned proofs on that branch. For a multi-file submission, include every file in the scoped build and axiom audit, including independent appendices. The collector checks the original types and records the accepted names and source locations in the batch metadata at integration.

## From the source to a Lean consumer

1. Read the fixed arXiv version or publisher edition and any supplement on which the result depends. Record a public edition URL, SHA-256 of the bytes actually read, and a theorem, equation or page locator. For arXiv, use a versioned PDF such as `https://arxiv.org/pdf/quant-ph/0005055v1`. Verify the document's title and edition before hashing it. Keep the full text locally. An absent, unreadable, abstract-only or mismatched original/supplement blocks the proposal; an explicitly approved exclusion is documented in the PR and is not a completed Paper.
2. Write down the quantifiers, hypotheses, conclusion, and the model in which they hold. For an algorithm, identify its oracle, error metric and normalization. For a cost claim, identify the counted operations. Use the public library's existing types and interfaces where their mathematical meaning agrees. Mark uncovered assumptions, corrections and additional proved consequences distinctly in the PR.
3. Create the paper module under `Qatlib/Papers/<PaperKey>/...`. Place genuinely reusable definitions in `Qatlib/Concepts` or `Qatlib/Foundations`. Copy the Apache copyright and authors header from a neighboring paper module, then follow its `module`, `public import` and visibility conventions. Give the public declarations English mathematical docstrings and cite the fixed source using the paired Metadata bibliography key and locator. Propose a needed new bibliography entry in the PR; only the maintainer updates the authoritative Metadata bibliography and synchronizes its compatibility mirror.
4. Where a reusable API needs a consumer check, use a disposable ordinary `module` outside the repository. Import the public leaf by name, apply its theorem at meaningful inputs, and check that no private helpers are required. Independent mathematical results deserve ordinary library modules, not permanent test targets.
5. Refresh the single sorted Lean aggregate import list. Do not write Metadata into the Lean repository.

```sh
python3 "$skill/scripts/register_paper.py" --refresh-imports-only
git diff --check
```

Review the import list and intended source changes, then stage and commit them on your topic branch. From the committed tree run the following checks (substitute all affected real leaf module names):

```sh
git rev-parse HEAD
lake exe get_cache
lake --wfail build Qatlib.Papers.PaperKey.Block.Result
lake lint
lake exe audit Qatlib.Papers.PaperKey.Block.Result
# If needed, build an ordinary disposable consumer against the compiled library:
lake --no-build lean ../PaperConsumer.lean
```

Report the exact commands, their outcomes, the commit tested, the exported declaration names and any importing consumer. Record failed or unavailable checks explicitly. Maintainers run the full integration axiom audit. The public repository runs kernel replay separately on a schedule. Contribution and release checks do not wait for it.

## Prepare a Metadata proposal

After testing the committed candidate, prepare the complete Metadata v4
Paper JSON using the shared schemas. It must contain the fixed source
digest, natural-language claims and source locators, actual FQN bindings
(or supplemental results), and four independent paper-level assessments in
`coverage_claims`. Compare the proved declarations with the fixed source.

| Dimension | What to check |
| --- | --- |
| `math` | Hypotheses, quantifiers, model, correctness and error bounds. |
| `asymptotic` | Complexity bounds as size or precision changes, including direction and computational model. |
| `circuit` | Gate sequences, oracles, register operations and compilation semantics. |
| `resource` | Costs in the source's units, including expected or worst-case assumptions. |

For each applicable dimension, record the original `target` and explain the
proved scope and remaining gaps in `boundary`. Grade the whole dimension
independently of theorem counts. A means full coverage, B a proved core
with specific gaps, C partial results or prerequisites, and D an applicable
target with no direct proof yet. Explain any `+` or `-` qualifier. A, B and C
including their variants require at least one actual `covered_by[].fqn`.
Use `not_applicable` only when the source has no target in that dimension,
give a `reason` and leave its evidence empty.

Export the actual compiled declaration registry for every module of the
Paper using the shared Metadata tool and actual compiled artifacts. Include
any other modules that supply cited binding evidence in the module list.

```sh
git ls-files -- Qatlib/Papers/PaperKey | grep '\.lean$' > ../paper-modules.txt
qatlib-metadata declarations --repo-root . --commit "$(git rev-parse HEAD)" \
  --namespace Qatlib --modules ../paper-modules.txt --out ../declarations.jsonl
```

Create a digest-bound **proposal** outside the Lean checkout using the paired
Metadata checkout and the registry from the tested commit.

```sh
python3 "$skill/scripts/register_paper.py" --key PaperKey \
  --record ../paper-v4.json --metadata-root ../qatlib-metadata-paired \
  --registry ../declarations.jsonl --proposal-out ../paper-proposal.json \
  --source ../paper.pdf --source-scope full
```

Repeat `--supplement PATH` for each pinned supplement. The helper verifies the actual bytes against the Paper digests; the contributor and maintainer must independently confirm completeness of the fixed original. Install the shared package from the paired Metadata checkout first.
The maintainer independently verifies the candidate inventory, determines the affected-paper set, reviews its four-dimensional assessments and applies the shared Metadata transition before publication. This public-fork helper requires the paired Public commit to be an ancestor; it is not the maintainer’s cross-history integration tool. For paper selection pass `--metadata-root ../qatlib-metadata-paired`
to the selection helper, using the tag `qatlib-<base Public commit>`.

## Submit the requested public PR

Contributors can fork `quantum-atlas-ai/qatlib` on GitHub, clone the fork, add the public repository as `upstream`, and start a topic branch from `upstream/main`. Put the source identity, edition, digest and locator, theorem and consumer names, coverage limits, tested commit and results in a PR body file. For a random selection include the draw's commit, seed and pool digest, plus the exclusions or custom pool needed to replay it.

When the contributor asks to submit, use the full SHA recorded during validation. The helper publishes that commit. Uncommitted files stay in the working tree.

```sh
python3 "$skill/scripts/submit_pr.py" --fork YOUR-ACCOUNT/YOUR-FORK \
  --tested-commit TESTED_40_DIGIT_SHA --title 'Prove the … bound for …' --body-file ../paper-pr.md
```

The helper verifies the fork relationship, checks the public Git ancestry, pushes the current topic commit to the specified fork, then opens or reuses a PR targeting **`quantum-atlas-ai/qatlib` → `main`**. Keep its URL and pushed commit. On a repeat submission, the supplied title and body replace the existing PR description if they changed. Include the new tested SHA when updating the branch. If a push or PR request fails, use the reported reason and retain the local branch and draw receipt.
