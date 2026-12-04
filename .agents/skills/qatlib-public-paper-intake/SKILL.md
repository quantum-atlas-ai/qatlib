---
name: qatlib-public-paper-intake
description: Contribute a source-scoped quantum-paper result to public Qatlib. Use for a supplied paper or a reproducible arXiv draw, public coverage lookup, a Lean proof and importing consumer, and a requested pull request from a contributor fork.
---

# Contribute a paper to Qatlib

Use a public checkout of `quantum-atlas-ai/qatlib`. The helpers use Python 3.9+ and Git. Submission also uses an authenticated GitHub CLI and Git HTTPS credentials. Read `CONTRIBUTING.en.md` or `CONTRIBUTING.md` in the selected checkout. [Public contribution guide](https://github.com/quantum-atlas-ai/qatlib/blob/main/CONTRIBUTING.en.md) In the commands below, run from the checkout root and set `skill=.agents/skills/qatlib-public-paper-intake`. An extracted copy can set `skill` to its own absolute directory.

## Select and check the paper

For a supplied PDF, read its title page and use the arXiv work, DOI or title to look it up. Start a new contribution from current public `main`. Record its commit, `lean-toolchain` and `lake-manifest.json`. Keep draw receipts and source files outside the checkout.

```sh
# A supplied arXiv work or edition, DOI, public catalog key or title
python3 "$skill/scripts/choose_paper.py" --paper 'quant-ph/0005055v1'

# A new draw, then replay using its public commit, seed and exclusions
python3 "$skill/scripts/choose_paper.py" > ../paper-draw.json
python3 "$skill/scripts/choose_paper.py" --replay ../paper-draw.json
```

A draw uses a read-only pool of 10,000 public arXiv work identifiers. It omits works already in the committed public paper catalog and any IDs supplied with `--exclude FILE`. `--seed TEXT` selects a specific draw. `--pool FILE` accepts an alternative UTF-8 list with one ID per line. Keep that file for replay. The receipt includes the pool and eligible-set digests. Replay requires the recorded commit in the checkout. A drawn work URL still needs an edition.

Inspect the selector's catalog entries, source-module mentions and bibliography match. Search alternate titles, DOI and arXiv identity separately if the paper changed names. Inspect the relevant Lean statements under `Qatlib/Papers`, and search `Qatlib/Foundations`, `Qatlib/Concepts` and `docs/references.bib` for reusable results. Some paper directories have no catalog entry. A source citation may refer to background work. For a bibliography-only hit, inspect the surrounding BibTeX entry and its associated paper keys, DOI and eprint, then look up the other identifiers. For example, `git grep -in -B 14 -A 14 -F 10.1090/conm/305/05215 HEAD -- docs/references.bib` leads to the arXiv identity of the amplitude-estimation paper. Check open public contributions by identifier, author/title and module key. This query searches the public PR text.

```sh
gh pr list --repo quantum-atlas-ai/qatlib --state open \
  --search '"quant-ph/0005055" in:title,body' --json number,title,url
```

For a partial formalization, identify the precise new obligation and coordinate overlapping files. If a random candidate is fully covered or its fixed source is inaccessible, record the reason and draw again with its canonical work ID in `--exclude` and the original `--seed`. Preserve a user-specified paper when reporting a duplicate or access limitation.

## Work on an assigned statement

When a planner has opened a draft PR, use its pinned Qatlib version, source locator and Lean statements. Fill the assigned proofs on that branch. For a multi-file submission, include every file in the scoped build and axiom audit, including independent appendices. The collector checks the original types and records the accepted names and source locations in the batch metadata at integration. Public contributors can read the bibliography shipped in `metadata/papers.json`; when present, `metadata/source.json` identifies its reviewed revision and checksum.

## From the source to a Lean consumer

1. Read the fixed arXiv version or publisher edition and any supplement on which the result depends. Record a public edition URL, SHA-256 of the bytes actually read, and a theorem, equation or page locator. For arXiv, use a versioned PDF such as `https://arxiv.org/pdf/quant-ph/0005055v1`. Verify the document's title and edition before hashing it. Keep the full text locally.
2. Write down the quantifiers, hypotheses, conclusion, and the model in which they hold. For an algorithm, identify its oracle, error metric and normalization. For a cost claim, identify the counted operations. Use the public library's existing types and interfaces where their mathematical meaning agrees. Mark uncovered assumptions, corrections and additional proved consequences distinctly in the PR.
3. Create the paper module under `Qatlib/Papers/<PaperKey>/...`. Place genuinely reusable definitions in `Qatlib/Concepts` or `Qatlib/Foundations`. Copy the Apache copyright and authors header from a neighboring paper module, then follow its `module`, `public import` and visibility conventions. Give the public declarations English mathematical docstrings and cite the fixed source using the public `docs/references.bib` key and locator. Add a bibliography entry if required.
4. Create a separate ordinary `module` in `verification/QatlibTests`. Import the public leaf by name and apply its theorem at meaningful inputs, for instance a boundary case or a nontrivial consumer with the source hypotheses. An existing example is [the one-item amplitude-estimation consumer](https://github.com/quantum-atlas-ai/qatlib/blob/main/verification/QatlibTests/AmpEstBrass00OneItemConsumer.lean). Check that the proof needs no access to local helpers from its defining file.
5. Register the public paper key and refresh both sorted aggregate import lists. Pass an external JSON file with `title`, `authors` (a list), `year` (a four-digit string), `modules` (paper `.lean` paths), and known `arxiv_id`, `arxiv_version_used` or `doi`. For an existing key, an object containing only `modules` extends its current record. Preserve previously verified editions and module links when reviewing the diff.

```sh
python3 "$skill/scripts/register_paper.py" --key PaperKey --record ../paper-record.json
git diff --check
```

Review the catalog, both import lists and all intended source changes, then stage and commit that diff on your topic branch. From the committed tree run the following checks.

```sh
git rev-parse HEAD
lake exe get_cache
lake --wfail build Qatlib.Papers.PaperKey.Block.Result QatlibTests.PaperKeyConsumer
lake lint
lake test
```

Substitute the two real module names. Report the exact commands, their outcomes, the commit tested, the exported declaration names and the importing consumer. Record a failed or unavailable gate explicitly.

## Submit the requested public PR

Contributors can fork `quantum-atlas-ai/qatlib` on GitHub, clone the fork, add the public repository as `upstream`, and start a topic branch from `upstream/main`. Put the source identity, edition, digest and locator, theorem and consumer names, coverage limits, tested commit and results in a PR body file. For a random selection include the draw's commit, seed and pool digest, plus the exclusions or custom pool needed to replay it.

When the contributor asks to submit, use the full SHA recorded during validation. The helper publishes that commit. Uncommitted files stay in the working tree.

```sh
python3 "$skill/scripts/submit_pr.py" --fork YOUR-ACCOUNT/YOUR-FORK \
  --tested-commit TESTED_40_DIGIT_SHA --title 'Prove the … bound for …' --body-file ../paper-pr.md
```

The helper verifies the fork relationship, checks the public Git ancestry, pushes the current topic commit to the specified fork, then opens or reuses a PR targeting **`quantum-atlas-ai/qatlib` → `main`**. Keep its URL and pushed commit. On a repeat submission, the supplied title and body replace the existing PR description if they changed. Include the new tested SHA when updating the branch. If a push or PR request fails, use the reported reason and retain the local branch and draw receipt.
