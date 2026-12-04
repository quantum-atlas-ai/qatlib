# Copyright (c) 2026 Qatlib Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Tell Lake which upstream Git checkouts already match this workflow's manifest."""
import json
import os
from pathlib import Path
import subprocess


def main():
    mirror = Path(os.environ.get("QATLAS_PKG_MIRROR", Path.home() / "pkg-mirror")) / ".lake/packages"
    if not mirror.is_dir():
        return
    manifest = json.loads(Path("lake-manifest.json").read_text(encoding="utf-8"))
    mapping = {}
    for package in manifest.get("packages", []):
        name, revision = package.get("name"), package.get("rev")
        if package.get("type") != "git" or not name or not revision:
            continue
        candidate = mirror / name.strip("«»")
        if not candidate.is_dir():
            continue
        result = subprocess.run(["git", "-C", candidate, "rev-parse", "HEAD"],
                                capture_output=True, text=True, check=False)
        if result.returncode == 0 and result.stdout.strip() == revision:
            mapping[name] = str(candidate.resolve())
    if mapping:
        with open(os.environ["GITHUB_ENV"], "a", encoding="utf-8") as env:
            env.write("LAKE_PKG_URL_MAP=" + json.dumps(mapping, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
