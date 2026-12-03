"""Offline behavior tests for the paper skill, using real Git repositories and a local PR API fixture."""

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1] / ".agents/skills/qatlib-public-paper-intake/scripts"
POOL = ".agents/skills/qatlib-public-paper-intake/references/candidates.txt"
UPSTREAM = "quantum-atlas-ai/qatlib"
FORK = "contributor/renamed-qatlib"

# No network service is contacted. Git itself transfers the objects between two bare repositories.
FAKE_GH = """#!/usr/bin/env python3
import json, os, subprocess, sys
from pathlib import Path
from urllib.parse import parse_qs, urlsplit
args = sys.argv[1:]
assert args[:3] == ['api','--hostname','github.com'], args
route = urlsplit(args[3]); state = Path(os.environ['PR_STATE']); fork = os.environ['FORK_PATH']
prs = json.loads(state.read_text()) if state.exists() else []
if route.path == 'repos/contributor/renamed-qatlib':
    data = {'full_name':'contributor/renamed-qatlib','fork':True,'default_branch':'main',
            'source':{'full_name':'quantum-atlas-ai/qatlib'}}
elif route.path == 'repos/contributor/unrelated':
    data = {'full_name':'contributor/unrelated','fork':False,'default_branch':'main'}
elif route.path == 'repos/quantum-atlas-ai/qatlib/pulls':
    if '--method' in args:
        assert args[4:] == ['--method','POST','--input','-']
        body = json.load(sys.stdin); owner, branch = body['head'].split(':',1)
        assert body['base'] == 'main' and owner == 'contributor' and body['head_repo'] == 'renamed-qatlib'
        sha = subprocess.check_output(['git','--git-dir',fork,'rev-parse','refs/heads/'+branch],text=True).strip()
        assert not prs
        data = {'number':1, 'html_url':'https://example.invalid/pull/1','base':{'ref':body['base']},
                'head':{'repo':{'full_name':owner+'/'+body['head_repo']},'ref':branch,'sha':sha},
                'title':body['title'],'body':body['body']}
        prs.append(data);state.write_text(json.dumps(prs))
    else:
        query = parse_qs(route.query); assert query['base']==['main'] and query['state']==['open']
        data = [p for p in prs if 'contributor:'+p['head']['ref'] in query['head']]
        for p in data:
            p['head']['sha'] = subprocess.check_output(['git','--git-dir',fork,'rev-parse','refs/heads/'+p['head']['ref']],text=True).strip()
elif route.path == 'repos/quantum-atlas-ai/qatlib/pulls/1':
    data = prs[0]
    if '--method' in args:
        assert args[4:] == ['--method','PATCH','--input','-']
        edits = json.load(sys.stdin);assert set(edits)=={'title','body'}
        data.update(edits)
    data['head']['sha'] = subprocess.check_output(['git','--git-dir',fork,'rev-parse','refs/heads/'+data['head']['ref']],text=True).strip()
    state.write_text(json.dumps(prs))
else: raise SystemExit('unexpected endpoint '+str(route))
print(json.dumps(data))
"""


class PublicPaperIntakeTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.upstream = self.root / "upstream.git"
        self.fork = self.root / "fork.git"
        self.repo = self.root / "checkout"
        self.repo.mkdir()
        self.env = {
            **os.environ,
            "GIT_CONFIG_GLOBAL": os.devnull,
            "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_ALLOW_PROTOCOL": "file",
            "GIT_TERMINAL_PROMPT": "0",
            "PYTHONDONTWRITEBYTECODE": "1",
            "GIT_AUTHOR_NAME": "Contributor",
            "GIT_COMMITTER_NAME": "Contributor",
            "GIT_AUTHOR_EMAIL": "contributor@example.invalid",
            "GIT_COMMITTER_EMAIL": "contributor@example.invalid",
        }
        self.git("init", "-q", "-b", "main")
        for name, prefix in [("Qatlib", ""), ("QatlibTests", "verification/")]:
            mod = name + (".Papers.Example.Main" if not prefix else ".ExampleConsumer")
            self.write(prefix + mod.replace(".", "/") + ".lean", "module\n\n-- math.CO/0205187v2\n")
            self.write(prefix + name + ".lean", f"module\n\npublic import {mod}\n")
        self.paper = {
            "title": "The Example: A Result",
            "authors": ["A. Author"],
            "year": "2002",
            "arxiv_id": "math.CO/0205187",
            "doi": "10.1234/Example",
            "modules": ["Qatlib/Papers/Example/Main.lean"],
        }
        self.write(
            "metadata/papers.json", json.dumps({"Example": self.paper}, indent=2, sort_keys=True) + "\n"
        )
        self.write("docs/references.bib", "@misc{CitedOnly, eprint={2101.00001}}\n")
        self.write(POOL, "math/0205187\n2101.00001\n2102.00001\n2103.00001\n")
        self.commit("public release")
        self.base = self.git("rev-parse", "HEAD")

    def command(self, args, ok=True):
        p = subprocess.run(args, cwd=self.repo, env=self.env, text=True, capture_output=True, check=False)
        if ok:
            self.assertEqual(p.returncode, 0, p.stderr)
        else:
            self.assertNotEqual(p.returncode, 0, p.stdout)
        return p

    def git(self, *args):
        return self.command(["git", *args]).stdout.strip()

    def tool(self, name, *args, ok=True):
        return self.command([sys.executable, "-B", str(SCRIPTS / (name + ".py")), *args], ok=ok)

    def choose(self, *args):
        return json.loads(self.tool("choose_paper", *args).stdout)

    def write(self, rel, text):
        p = self.repo / rel
        p.parent.mkdir(exist_ok=True, parents=True)
        p.write_text(text, encoding="utf-8")
        return p

    def commit(self, message):
        self.git("add", "--all")
        self.git("commit", "-qm", message)

    def test_identifiers_editions_titles_and_citations(self):
        for query in [
            "https://arxiv.org/pdf/math.CO/0205187v2.pdf",
            "arXiv:math/0205187v1",
            "https://doi.org/10.1234/EXAMPLE",
            "The example — a result",
            "Example",
        ]:
            with self.subTest(query=query):
                result = self.choose("--paper", query)
                self.assertEqual([p["key"] for p in result["indexed"]], ["Example"])
        arxiv = self.choose("--paper", "https://arxiv.org/pdf/math.CO/0205187v2.pdf")
        self.assertEqual(arxiv["url"], "https://arxiv.org/abs/math/0205187v2")
        self.assertIn(self.paper["modules"][0], arxiv["source_mentions"])
        cited = self.choose("--paper", "2101.00001")
        self.assertFalse(cited["indexed"])
        self.assertTrue(cited["bibliography_mention"])
        self.tool("choose_paper", "--paper", "https://arxiv.org/abs/bad", ok=False)

    def test_replay_at_recorded_revision_and_exclusions(self):
        exclude = self.root / "exclude.txt"
        exclude.write_text("2103.00001v2\n")
        first = self.choose("--seed", "reader", "--exclude", str(exclude))
        self.assertEqual(first["eligible_count"], 2)
        self.assertEqual(first["base"], self.base)
        receipt = self.root / "draw.json"
        receipt.write_text(json.dumps(first))
        chosen = first["arxiv_id"]
        catalog = {"Example": self.paper, "New": {**self.paper, "arxiv_id": chosen, "title": "New result"}}
        self.write("metadata/papers.json", json.dumps(catalog))
        self.write(POOL, "2100.11111\n")
        self.commit("new release")
        self.assertEqual(self.choose("--replay", str(receipt)), first)
        self.assertEqual(self.choose("--seed", "reader")["arxiv_id"], "2100.11111")
        self.assertEqual(
            self.choose("--revision", self.base, "--seed", "reader", "--exclude", str(exclude)), first
        )
        self.assertTrue(self.choose()["seed"])

    def test_pool_order_versions_mismatch_and_exhaustion(self):
        pool = self.root / "custom.txt"
        pool.write_text("math.CO/0205187v3\n2102.00001v2\n2101.00001\n")
        first = self.choose("--pool", str(pool), "--seed", "x")
        self.assertEqual(first["eligible_count"], 2)
        receipt = self.root / "draw.json"
        receipt.write_text(json.dumps(first))
        pool.write_text("# same logical works\n2101.00001v1\nmath/0205187\n2102.00001\n2101.00001\n")
        self.assertEqual(self.choose("--pool", str(pool), "--replay", str(receipt)), first)
        pool.write_text("2101.00001\n")
        self.tool("choose_paper", "--pool", str(pool), "--replay", str(receipt), ok=False)
        self.tool("choose_paper", "--pool", str(pool), "--exclude", str(pool), ok=False)
        self.tool("choose_paper", "--replay", str(receipt), ok=False)
        self.tool("choose_paper", "--revision", "no-such-revision", "--seed", "x", ok=False)

    def test_register_refresh_extend_and_repeat(self):
        mod = "Qatlib/Papers/New/Estimate.lean"
        extra = "Qatlib/Papers/New/Another.lean"
        self.write(mod, "module\n")
        self.write("verification/QatlibTests/NewConsumer.lean", "module\n")
        rec = self.root / "record.json"
        rec.write_text(
            json.dumps(
                {
                    "title": "New",
                    "authors": ["B. Author"],
                    "year": 2020,
                    "arxiv_id": "2102.00001v2",
                    "modules": [mod],
                }
            )
        )
        reg = lambda: self.tool("register_paper", "--key", "New", "--record", str(rec)).stdout
        self.assertIn("metadata/papers.json", reg())
        self.assertEqual(reg(), "")
        self.assertIn("public import Qatlib.Papers.New.Estimate", (self.repo / "Qatlib.lean").read_text())
        self.assertIn(
            "public import QatlibTests.NewConsumer", (self.repo / "verification/QatlibTests.lean").read_text()
        )
        self.write(extra, "module\n")
        rec.write_text(json.dumps({"modules": [extra]}))
        reg()
        stored = json.loads((self.repo / "metadata/papers.json").read_text())["New"]
        self.assertEqual(stored["modules"], sorted([mod, extra]))
        self.assertEqual(stored["arxiv_version_used"], "2102.00001v2")
        before = self.git("diff")
        rec.write_text(json.dumps({**self.paper, "arxiv_id": "math/0205187v3", "modules": [mod]}))
        self.tool("register_paper", "--key", "Other", "--record", str(rec), ok=False)
        self.assertEqual(self.git("diff"), before)

    def test_record_edition_and_paper_directory_are_consistent(self):
        original = {**self.paper, "arxiv_version_used": "v2"}
        catalog_file = self.write("metadata/papers.json", json.dumps({"Example": original}))
        outside = "Qatlib/Papers/Different/Result.lean"
        self.write(outside, "module\n")
        rec = self.root / "record.json"
        before = catalog_file.read_bytes()
        for changes in [
            {"arxiv_version_used": "different-paper-v9"},
            {"arxiv_version_used": "v3"},
            {"arxiv_id": "math/0205187v1"},
            {"arxiv_id": "math/0205187v2", "arxiv_version_used": "v1"},
            {"modules": [outside]},
        ]:
            with self.subTest(changes=changes):
                rec.write_text(json.dumps({"modules": original["modules"], **changes}))
                self.tool("register_paper", "--key", "Example", "--record", str(rec), ok=False)
                self.assertEqual(catalog_file.read_bytes(), before)
        rec.write_text(json.dumps({"modules": original["modules"], "arxiv_version_used": "math/0205187v2"}))
        self.tool("register_paper", "--key", "Example", "--record", str(rec))
        self.assertEqual(json.loads(catalog_file.read_text())["Example"]["arxiv_version_used"], "v2")

    def test_concurrent_registrations_keep_both_papers(self):
        jobs = []
        for key in ["First", "Second"]:
            mod = f"Qatlib/Papers/{key}/Result.lean"
            self.write(mod, "module\n")
            record = self.root / f"{key}.json"
            record.write_text(
                json.dumps({"title": key, "authors": ["A. Author"], "year": "2020", "modules": [mod]})
            )
            command = [
                sys.executable,
                "-B",
                str(SCRIPTS / "register_paper.py"),
                "--key",
                key,
                "--record",
                str(record),
            ]
            jobs.append(
                subprocess.Popen(
                    command,
                    cwd=self.repo,
                    env=self.env,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    text=True,
                )
            )
        for job in jobs:
            _, err = job.communicate(timeout=30)
            self.assertEqual(job.returncode, 0, err)
        self.assertEqual(
            set(json.loads((self.repo / "metadata/papers.json").read_text())), {"Example", "First", "Second"}
        )

    def test_real_git_fork_push_and_pr_reuse(self):
        self.git("clone", "-q", "--bare", str(self.repo), str(self.upstream))
        self.git("clone", "-q", "--bare", str(self.upstream), str(self.fork))
        self.git("config", f"url.{self.upstream.as_uri()}.insteadOf", f"https://github.com/{UPSTREAM}.git")
        self.git("config", f"url.{self.fork.as_uri()}.insteadOf", f"https://github.com/{FORK}.git")
        fake = self.root / "gh"
        fake.write_text(FAKE_GH)
        fake.chmod(0o755)
        state = self.root / "pr.json"
        self.env.update(
            {
                "PATH": str(self.root) + os.pathsep + self.env["PATH"],
                "PR_STATE": str(state),
                "FORK_PATH": str(self.fork),
            }
        )
        body = self.root / "body.md"
        body.write_text("Fixed source and consumer.\n\n`literal` $symbols\n")

        def submit(fork=FORK, ok=True, extra=()):
            return self.tool(
                "submit_pr", "--fork", fork, "--title", "Add a paper", "--body-file", str(body), *extra, ok=ok
            )

        submit(ok=False)  # default branch
        self.git("switch", "-qc", "paper/new-estimate")
        submit(ok=False)  # no contribution yet
        self.write("Qatlib/Papers/New/Estimate.lean", "module\n")
        self.commit("add estimate")
        submit(UPSTREAM, ok=False)
        submit("contributor/unrelated", ok=False)
        first = json.loads(submit().stdout)
        self.assertEqual(
            self.git("--git-dir", str(self.fork), "rev-parse", "paper/new-estimate"), first["pushed_commit"]
        )
        self.write("verification/QatlibTests/NewConsumer.lean", "module\n")
        self.commit("add normal consumer")
        body.write_text("Updated consumer at " + self.git("rev-parse", "HEAD") + "\n")
        second = json.loads(submit().stdout)
        self.assertNotEqual(first["pushed_commit"], second["pushed_commit"])
        self.write("verification/QatlibTests/NewConsumer.lean", "module\n-- local work in progress\n")
        submit(ok=False)
        submit(ok=False, extra=("--tested-commit", self.base))
        committed = json.loads(submit(extra=("--tested-commit", second["pushed_commit"])).stdout)
        self.assertEqual(committed["pushed_commit"], second["pushed_commit"])
        self.assertEqual(first["url"], second["url"])
        self.assertEqual(second["pushed_commit"], self.git("rev-parse", "HEAD"))
        prs = json.loads(state.read_text())
        self.assertEqual(len(prs), 1)
        self.assertEqual(prs[0]["body"], body.read_text())
        self.assertEqual(
            self.git("--git-dir", str(self.upstream), "show-ref"), self.base + " refs/heads/main"
        )
        self.assertEqual(self.git("--git-dir", str(self.fork), "rev-parse", "main"), self.base)


if __name__ == "__main__":
    unittest.main()
