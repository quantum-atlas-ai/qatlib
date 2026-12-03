#!/usr/bin/env python3
"""Push the current topic commit to a contributor fork and open or reuse its public Qatlib PR."""

import argparse
import json
import re
import subprocess
from pathlib import Path
from urllib.parse import urlencode

UPSTREAM = "quantum-atlas-ai/qatlib"


def api(endpoint, payload=None, method="POST"):
    command = ["gh", "api", "--hostname", "github.com", endpoint]
    if payload is not None:
        command.extend(["--method", method, "--input", "-"])
    return json.loads(
        subprocess.check_output(
            command, text=True, encoding="utf-8", input=json.dumps(payload) if payload is not None else None
        )
    )


def submit(repo, fork, title, body, tested_commit=None):
    def git(*args):
        return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()

    if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", fork) or fork.casefold() == UPSTREAM:
        raise ValueError("Pass your GitHub fork as OWNER/REPOSITORY.")
    info = api("repos/" + fork)
    network = info.get("source") or info.get("parent") or {}
    if not info.get("fork") or network.get("full_name", "").casefold() != UPSTREAM:
        raise ValueError(f"{fork} is not a fork of {UPSTREAM}.")
    fork = info["full_name"]
    branch = git("symbolic-ref", "--quiet", "--short", "HEAD")
    if branch in ("main", info["default_branch"]):
        raise ValueError("Switch to the contribution topic branch before submission.")
    head = git("rev-parse", "HEAD")
    if tested_commit is not None:
        if not re.fullmatch(r"[0-9a-fA-F]{40}", tested_commit) or tested_commit.lower() != head:
            raise ValueError(f"The tested commit must be the exact current topic head {head}.")
    elif git("status", "--porcelain", "--untracked-files=normal"):
        raise ValueError(
            "There are uncommitted files. Commit and test the intended changes, or use --tested-commit SHA to submit only an already-tested HEAD."
        )
    git("fetch", "--quiet", "--no-tags", f"https://github.com/{UPSTREAM}.git", "refs/heads/main")
    base = git("merge-base", head, "FETCH_HEAD")
    if not git("diff", "--name-only", base, head):
        raise ValueError("This topic has no changes relative to its public main base.")

    owner, name = fork.split("/")
    endpoint = f"repos/{UPSTREAM}/pulls"
    query = urlencode({"state": "open", "base": "main", "head": f"{owner}:{branch}"})

    def existing():
        for pr in api(endpoint + "?" + query):
            if (pr["head"]["repo"] or {}).get("full_name", "").casefold() == fork.casefold() and pr["head"][
                "ref"
            ] == branch:
                return pr
        return None

    fork_url = f"https://github.com/{fork}.git"
    reference = "refs/heads/" + branch
    git("push", "--", fork_url, head + ":" + reference)
    remote_head = git("ls-remote", "--exit-code", fork_url, reference).split()[0]
    if remote_head != head:
        raise ValueError("The fork branch changed while submitting. Inspect its current head.")
    pr = existing()
    if pr is None:
        try:
            pr = api(
                endpoint,
                {
                    "base": "main",
                    "head": f"{owner}:{branch}",
                    "head_repo": name,
                    "title": title,
                    "body": body,
                },
            )
        except subprocess.CalledProcessError:
            pr = existing()  # Recover a successful create whose reply was lost, or a concurrent submission.
            if pr is None:
                raise
    if pr["title"] != title or (pr["body"] or "") != body:
        pr = api(endpoint + "/" + str(pr["number"]), {"title": title, "body": body}, method="PATCH")
    if pr["head"]["sha"] != head:
        pr = api(endpoint + "/" + str(pr["number"]))
        if pr["head"]["sha"] != head:
            raise ValueError(
                f"Fork has {head}, but {pr['html_url']} reports {pr['head']['sha']}. Recheck that PR."
            )
    return {
        "url": pr["html_url"],
        "base_repository": UPSTREAM,
        "base_branch": "main",
        "head_repository": fork,
        "head_branch": branch,
        "pushed_commit": head,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--fork", required=True, help="Your GitHub fork, e.g. octocat/qatlib")
    parser.add_argument("--title", required=True)
    parser.add_argument("--body-file", required=True, type=Path)
    parser.add_argument(
        "--tested-commit", help="Full tested topic SHA; submit that HEAD even with unrelated local changes"
    )
    args = parser.parse_args()
    try:
        result = submit(
            args.repo, args.fork, args.title, args.body_file.read_text(encoding="utf-8"), args.tested_commit
        )
        print(json.dumps(result, indent=2))
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f"Submission failed: {exc}\n")


if __name__ == "__main__":
    main()
