"""Resolve stable paper-library tags without checking out or executing domain code."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess
import tempfile
import time
from urllib.request import urlopen

from build_live_portal import (SOURCE_INDEX, refresh_source, incoming_transfers, read_pinned_bytes,
                               resolve_transfers, transfer_receipt, transfer_table)

HOST = "https://github.com/quantum-atlas-ai/"
SITE = "https://quantum-atlas-ai.github.io/qatlib/"
VERSION = re.compile(r"v([1-9][0-9]{3})\.([1-9]|1[0-2])\.([1-9][0-9]*)")
SHA = re.compile("[0-9a-f]{40}")


def stable_tags(lines):
    """Use the peeled commit of annotated tags. Ignore pilots, prereleases and toolchain tags."""
    direct, peeled = {}, {}
    for line in lines.splitlines():
        oid, ref = line.split()
        tag = ref.removeprefix("refs/tags/").removesuffix("^{}")
        if ref.startswith("refs/tags/") and VERSION.fullmatch(tag) and SHA.fullmatch(oid):
            (peeled if ref.endswith("^{}") else direct)[tag] = oid
    return {tag: peeled.get(tag, oid) for tag, oid in direct.items()}


def order(tag):
    return tuple(map(int, VERSION.fullmatch(tag).groups()))


def git(*args):
    for attempt in range(3):
        try:
            return subprocess.check_output(["git", *args], text=True, timeout=120).strip()
        except (subprocess.CalledProcessError, subprocess.TimeoutExpired):
            if attempt == 2:
                raise
            time.sleep(2 ** attempt)


def remote(name):
    if not re.fullmatch("Qatlib[A-Za-z]+|qatlib|qatlib-metadata", name):
        raise ValueError("Unknown repository name")
    return HOST + name + ".git"


def tags(name):
    return stable_tags(git("ls-remote", "--tags", remote(name), "refs/tags/v*"))


def latest(name, refs, old):
    if not refs:
        raise ValueError(f"{name} has no stable library tag")
    tag = max(refs, key=order)
    if old.get("tag") and refs.get(old["tag"]) != old["revision"]:
        raise ValueError(f"{name}: previously indexed tag moved or disappeared")
    return tag, refs[tag]


def snapshot(name, sha, directory):
    if not SHA.fullmatch(sha):
        raise ValueError("Expected immutable revision")
    repo = directory / name
    git("init", "--quiet", "--bare", str(repo))
    fetch(repo, name, sha)
    return repo


def fetch(repo, name, sha):
    if not SHA.fullmatch(sha):
        raise ValueError(f"{name}: invalid commit")
    # A second fetch for the reviewed code can trigger background repacking.
    # The scratch repository is discarded immediately after reading the snapshot.
    git("-C", str(repo), "fetch", "--no-auto-maintenance", "--quiet",
        "--depth=1", "--no-tags", remote(name), sha)
    if git("-C", str(repo), "rev-parse", "FETCH_HEAD^{commit}") != sha:
        raise ValueError(f"{name}: snapshot mismatch")


def dependency_pair(baseline, versions, pair):
    """Verify the library's own dependency pair, including older baseline formats."""
    ref, public = baseline["reference_metadata"], baseline["qatlib"]
    version = ref["tag"]
    if (not VERSION.fullmatch(version) or versions["qatlib"].get(version) != public
            or versions["qatlib-metadata"].get(version) != ref["commit"]):
        raise ValueError("Qatlib and Metadata release tags do not match the baseline")
    if public == pair["public_commit"]:
        if ref["commit"] != pair["metadata_commit"]:
            raise ValueError("Conflicting companion Metadata for the same release")
        return pair
    url = f"https://raw.githubusercontent.com/quantum-atlas-ai/qatlib/{public}/lean-toolchain"
    toolchain = read_pinned_bytes(url, 256).decode().strip()
    return {"public_commit": public, "metadata_commit": ref["commit"],
            "package": {"version": version[1:]}, "lean_toolchain": toolchain}


def previous_navigation():
    """Read the last deployed pins. A missing site can be bootstrapped from the reviewed index."""
    with urlopen(SITE + "site-release.json", timeout=20) as response:
        manifest = json.load(response)
    path = manifest["paperSources"]
    if not re.fullmatch(r"assets/paper-sources-[0-9a-f]{16}\.json", path):
        raise ValueError("Invalid navigation path")
    with urlopen(SITE + path, timeout=20) as response:
        payload = response.read()
    if not path.endswith(hashlib.sha256(payload).hexdigest()[:16] + ".json"):
        raise ValueError("Navigation digest mismatch")
    return manifest, json.loads(payload)


def update(registry, pair, *, scheduled=False):
    base = json.loads(registry.read_bytes())
    domains = [n for n in base if n != "Qatlib"]
    manifest, deployed = previous_navigation()
    with ThreadPoolExecutor(max_workers=5) as pool:
        names = ["qatlib", "qatlib-metadata", *domains]
        versions = dict(zip(names, pool.map(tags, names)))
    releases = {}
    for name in domains:
        last = deployed.get(name, {})
        refs = versions[name]
        latest(name, refs, base[name])
        releases[name] = latest(name, refs, last)
        if last.get("tag") and (not base[name].get("tag") or order(last["tag"]) > order(base[name]["tag"])):
            base[name] = {**last, **{k: base[name][k] for k in ("en", "zh")}}
    unchanged = all((deployed.get(n, {}).get("tag"), deployed.get(n, {}).get("revision")) == pin
                    for n, pin in releases.items())
    if (scheduled and unchanged and manifest["revision"] == pair["public_commit"]
            and manifest["portal_revision"] == git("rev-parse", "HEAD")
            and manifest["metadata"]["revision"] == pair["metadata_commit"]):
        return False

    transfers = transfer_table()

    def resolve(name):
        core = name == "Qatlib"
        tag, rev = (None, pair["metadata_commit"]) if core else releases[name]
        old = base[name]
        incoming = incoming_transfers(name, transfers)
        verified = not incoming or old.get("transfer_receipt") == transfer_receipt(old, incoming)
        complete = "navigation" in old if core else old.get("tag") == tag and old["count"] > 0 and verified
        if rev == old["revision"] and complete:
            return old
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            checkout = snapshot("qatlib-metadata" if core else name, rev, directory)
            lock = pair
            if not core:
                def read_json(path):
                    return json.loads(git("-C", str(checkout), "show", rev + ":" + path))
                baseline = read_json("workflow/baseline.json")
                lock = dependency_pair(baseline, versions, pair)
                libs = read_json("metadata/manifest.json")["libraries"]
                code, = [lib["commit"] for lib in libs if lib["namespace"] == name]
                if code != rev:
                    fetch(checkout, name, code)
            path = directory / "source.json"
            path.write_text(json.dumps({name: old}))
            refresh_source(name, checkout, lock, path, tag=tag, revision=rev)
            return json.loads(path.read_bytes())[name]

    with ThreadPoolExecutor(max_workers=4) as pool:
        result = dict(zip(base, pool.map(resolve, base)))
    if not all(result[n].get("tag") and result[n]["count"] > 0 for n in domains):
        raise ValueError("Every domain must publish a tagged, nonempty paper collection")
    classes = result["Qatlib"]["groups"]
    routes = resolve_transfers(result, [key for ids in classes.values() for key in ids], transfers)
    print("Verified paper transfers", len(routes))
    for name in domains:
        print(name, result[name]["tag"], result[name]["revision"], result[name]["count"])
    registry.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    return True


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pairing", required=True, type=Path)
    parser.add_argument("--scheduled", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    changed = update(SOURCE_INDEX, json.loads(args.pairing.read_bytes()), scheduled=args.scheduled)
    if args.output:
        with args.output.open("a") as stream:
            print("ready=" + str(changed).lower(), file=stream)
