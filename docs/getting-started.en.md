# Getting Started & Cache Guide

> 🌐 [中文版](./getting-started.md)

This guide covers toolchain installation, using `Qatlib` as a downstream dependency, fetching the three-tier prebuilt cache for local development, and troubleshooting common build or editor issues.

## 1. Prerequisites

1. **Install `elan` (Lean 4 version manager)**:
   Follow the [official Lean 4 quickstart](https://lean-lang.org/lean4/doc/quickstart.html) to install `elan`. When you enter the repository directory, `elan` automatically downloads and activates the pinned toolchain specified in [`lean-toolchain`](../lean-toolchain) (`leanprover/lean4:v4.35.0`).
2. **Recommended hardware**:
   - With prebuilt caches (`lake exe get_cache`): at least **15 GB** of free disk space and **8 GB+** RAM.
   - Building the entire library from scratch without cache: **16 GB+** RAM and a multi-core CPU.

## 2. Using `Qatlib` as a Downstream Dependency

Choose a [release](https://github.com/quantum-atlas-ai/qatlib/releases) and copy its [`lean-toolchain`](../lean-toolchain) into your project. This `lakefile.toml` example uses `leanprover/lean4:v4.35.0`. For proofs in a domain library, first check the [Qatlib version that library pins](https://quantum-atlas-ai.github.io/qatlib/en/papers.html?tab=build).

```toml
[[require]]
name = "Qatlib"
git = "https://github.com/quantum-atlas-ai/qatlib.git"
rev = "v2026.12.16"
```

When you first add Qatlib, run `lake update Qatlib` in the downstream project and commit `lake-manifest.json`. After an intentional upgrade, repeat the preparation step for the new revision. A clone of Qatlib already includes its lock file.

Use `lake exe Qatlib/get_cache` in a downstream project to select Qatlib's cache client. At the Qatlib repository root you can shorten this to `lake exe get_cache`.

### <a id="first-build"></a>Choose the work for the first build

At the Qatlib repository root, `lake exe cache get` runs the Mathlib cache client and then prepares Physlib and Qatlib artifacts for `lake build`. Use `lake exe mathlib/cache get` for Mathlib alone. Requests with arguments go directly to Mathlib. A subsequent build can still compile missing outputs from source.

Start with a concrete theorem module. The first command parses Lean imports and reports counts. A Mathlib root can itself import many modules. The second command prepares the selected dependencies and checks them with Lake.

```bash
lake exe Qatlib/get_cache --plan Qatlib.Papers.GroverSearch96.MainResults.GainConvergence
lake exe Qatlib/get_cache --only Qatlib.Papers.GroverSearch96.MainResults.GainConvergence
```

```lean
import Qatlib.Papers.GroverSearch96.MainResults.GainConvergence

#check Qatlib.Papers.GroverSearch96.MainResults.gain_formula
```

You can list several exact modules separated by spaces. Lake may first install the pinned packages and build the cache clients. The targeted path asks the Mathlib cache for the upstream roots and loads Physlib mappings only when needed. For a very long argument list it requests the full Mathlib cache. Qatlib mappings come from the current revision or its matching source tree. Lake selects artifacts by dependency hash. A missing target returns a failure from `--only`, which never falls back to compiling Qatlib. Check connectivity and the pin before retrying. Neither a successful download nor a cache-only check audits proofs.

For a small selection, downloading a revision manifest and setting up the cache can take longer than compiling the files. If the plan shows just a few Qatlib modules and no external dependencies, try `--source` first.

For a source build, start **instead** in a fresh checkout with the same lock. Choose one command below. These commands prepare upstream caches, ignore Qatlib artifact mappings and retain existing local build traces. Use a fresh checkout for independent measurements. A retry in the same checkout can reuse completed work.

```bash
lake exe get_cache --source Qatlib.Papers.GroverSearch96.MainResults.GainConvergence
```

The next command requests every Qatlib module. Run it only if you need the full build. When measuring full compilation including dependencies, start with clean dependency build directories and an empty cache and run `LAKE_ARTIFACT_CACHE=false lake --no-cache build Qatlib` in a POSIX shell. That route also compiles Mathlib and Physlib and can take much longer.

```bash
lake exe get_cache --source Qatlib
```

For a memory-constrained POSIX host, begin with `LEAN_NUM_THREADS=2` before the command, or set `$env:LEAN_NUM_THREADS = "2"` in PowerShell. Reduce it to 1 on memory pressure. Place the checkout and caches on fast local storage. Keep partial output after a failure. Avoid running a second build while unpacking dependencies. For normal edits after preparation use `lake build +Qatlib.Papers.GroverSearch96.MainResults.GainConvergence`. The umbrella import and the full audit traverse the library.

## 3. Local Development, Three-Tier Cache & Incremental Builds

### 3.1 Cloning and Fetching the Cache

```bash
git clone https://github.com/quantum-atlas-ai/qatlib.git
cd qatlib

# Fetch all three tiers of prebuilt caches
lake exe get_cache
```

`lake exe get_cache` (implemented in [`scripts/get_cache.lean`](../scripts/get_cache.lean)) runs three steps in sequence:
1. The Mathlib client first restores the requested mathematical dependencies. For query lower bounds, it extracts `Archive.Sensitivity` from the Mathlib package directory. This keeps the files next to their owning package and uses the project’s locked dependencies.
2. **Physlib** uses its package cache service and the scope for the pinned toolchain.
3. **Qatlib** registers mappings and downloads available archives. Lake materializes the required outputs during a build.

The no-argument command retains best-effort cache preparation. A subsequent `lake build Qatlib` may compile every missing module. To avoid unexpected compilation, use the targeted `--only` command or verify the entire prepared tree with `lake --no-build build Qatlib`.

### 3.2 Targeted Builds & Unified Linter

Once the cache is populated, `lake build` only recompiles modified files and their downstream dependents:

```bash
# Build a specific module (recommended for day-to-day development)
lake build Qatlib.Foundations.Information.Channels.ChannelTheory.ChoiKraus
lake build Qatlib.Papers.GroverSearch96.MainResults.GainConvergence

# Build the entire library
lake build Qatlib

# Run fast static style and module import checks (~1 second)
lake lint

# Run kernel-level zero-sorryAx and standard-axiom verification on compiled .olean files
lake exe audit
```

## 4. VS Code Setup & Troubleshooting

1. **Open the repository root folder**:
   After installing the official [Lean 4 extension](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4), always open the top-level `qatlib` directory via **File → Open Folder** (do not open a subdirectory such as `Qatlib/Papers` directly, or Lake will not find `lakefile.toml` and `lean-toolchain`).
2. **Go-to-Definition and hover support**:
   After running `lake exe get_cache`, `lean --server` reuses the prebuilt `.olean` and `.ilean` artifacts from the local Lake cache directly without recompiling imported modules in the background.
3. **Troubleshooting**:
   - If you encounter stale or mismatched `.olean` errors after switching branches, re-run `lake exe get_cache`.
   - To reset local build outputs completely, run `lake clean` followed by `lake exe get_cache && lake build`.
