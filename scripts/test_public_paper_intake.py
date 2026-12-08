"""Offline behavior tests for the paper skill, using real Git repositories and a local PR API fixture."""

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1] / ".agents/skills/qatlib-public-paper-intake/scripts"
METADATA_IMPLEMENTATION = Path(os.environ.get("QATLIB_METADATA_CHECKOUT", "missing-metadata-checkout")).resolve()
if not (METADATA_IMPLEMENTATION / "tests/v4/fixtures/metadata/manifest.json").is_file():
    raise SystemExit("Set QATLIB_METADATA_CHECKOUT to a pinned Metadata v4 source checkout")
sys.path.insert(0, str(METADATA_IMPLEMENTATION / "python"))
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
            "PYTHONPATH": str(METADATA_IMPLEMENTATION / "python"),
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
        self.write("Qatlib/Papers/QuantumSearch05/MainResults/Basic.lean", "module\n\n-- quant-ph/0503205v1\n")
        self.write(
            "Qatlib/Papers/QuantumSearch05/MainResults/UncertaintyLaw.lean",
            "module\n\n-- quant-ph/0503205v1\n",
        )
        self.write(
            "Qatlib.lean",
            "module\n\npublic import Qatlib.Papers.QuantumSearch05.MainResults.Basic\n"
            "public import Qatlib.Papers.QuantumSearch05.MainResults.UncertaintyLaw\n",
        )
        self.write("metadata/README.md", "# Metadata is external\n")
        self.write("lean-toolchain", "lean\n")
        self.write("docs/references.bib", "@misc{CitedOnly, eprint={2101.00001}}\n")
        self.write(POOL, "quant-ph/0503205\n2101.00001\n2102.00001\n2103.00001\n")
        self.commit("public release")
        self.base = self.git("rev-parse", "HEAD")
        self.metadata_root = self.root / "metadata-paired"
        shutil.copytree(METADATA_IMPLEMENTATION / "tests/v4/fixtures/metadata", self.metadata_root / "metadata")
        self.metadata_git("init", "-q", "-b", "main")
        (self.metadata_root/"code-marker.txt").write_text("fixed package code")
        self.metadata_git("add","code-marker.txt")
        self.pair(self.base)

    def metadata_git(self, *args, ok=True):
        result = subprocess.run(["git", *args], cwd=self.metadata_root, env=self.env,
                                text=True, capture_output=True, check=False)
        if ok:
            self.assertEqual(result.returncode, 0, result.stderr)
        else:
            self.assertNotEqual(result.returncode, 0, result.stdout)
        return result.stdout.strip()

    def pair(self, public_commit):
        manifest_path = self.metadata_root / "metadata/manifest.json"
        manifest = json.loads(manifest_path.read_text())
        manifest["libraries"][0]["commit"] = public_commit
        manifest_path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
        self.metadata_git("add", "metadata")
        self.metadata_git("commit", "-m", "pair exact public commit")
        self.metadata_git("tag", "qatlib-" + public_commit)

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
            "https://arxiv.org/pdf/quant-ph/0503205v1.pdf",
            "arXiv:quant-ph/0503205v1",
            "https://doi.org/10.1103/PhysRevLett.95.150501",
            "A different kind of quantum search",
            "QuantumSearch05",
        ]:
            with self.subTest(query=query):
                result = self.choose("--metadata-root", str(self.metadata_root), "--paper", query)
                self.assertEqual([p["key"] for p in result["indexed"]], ["QuantumSearch05"])
        arxiv = self.choose(
            "--metadata-root", str(self.metadata_root),
            "--paper", "https://arxiv.org/pdf/quant-ph/0503205v1.pdf",
        )
        self.assertEqual(arxiv["url"], "https://arxiv.org/abs/quant-ph/0503205v1")
        self.assertEqual(
            arxiv["indexed"][0]["modules"],
            [
                "Qatlib/Papers/QuantumSearch05/MainResults/Basic.lean",
                "Qatlib/Papers/QuantumSearch05/MainResults/UncertaintyLaw.lean",
            ],
        )
        self.assertIn("Qatlib/Papers/QuantumSearch05/MainResults/Basic.lean", arxiv["source_mentions"])
        self.tool(
            "choose_paper", "--metadata-root", str(self.metadata_root),
            "--paper", "https://arxiv.org/abs/bad", ok=False,
        )

    def test_replay_at_recorded_revision_and_exclusions(self):
        exclude = self.root / "exclude.txt"
        exclude.write_text("2103.00001v2\n")
        first = self.choose(
            "--metadata-root", str(self.metadata_root),
            "--seed", "reader", "--exclude", str(exclude),
        )
        self.assertEqual(first["eligible_count"], 2)
        self.assertEqual(first["base"], self.base)
        receipt = self.root / "draw.json"
        receipt.write_text(json.dumps(first))
        chosen = first["arxiv_id"]
        self.write(POOL, "2100.11111\n")
        self.commit("replace pool")
        new_base = self.git("rev-parse", "HEAD")
        self.pair(new_base)
        self.tool("choose_paper", "--metadata-root", str(self.metadata_root), "--replay", str(receipt), ok=False)
        self.metadata_git("checkout", "--detach", "qatlib-" + self.base)
        self.assertEqual(self.choose("--metadata-root", str(self.metadata_root), "--replay", str(receipt)), first)
        self.metadata_git("checkout", "--detach", "qatlib-" + new_base)
        self.assertEqual(
            self.choose("--metadata-root", str(self.metadata_root), "--seed", "reader")["arxiv_id"],
            "2100.11111",
        )
        self.assertTrue(self.choose("--metadata-root", str(self.metadata_root))["seed"])

    def test_authoritative_tag_and_clean_data_required(self):
        self.tool("choose_paper", "--seed", "no-fallback", ok=False)
        self.tool("register_paper", "--key", "Legacy", ok=False)
        path = self.metadata_root / "metadata/manifest.json"
        original = path.read_text()
        path.write_text(original + "\n")
        self.tool("choose_paper", "--metadata-root", str(self.metadata_root), "--seed", "dirty", ok=False)
        path.write_text(original)
        (self.metadata_root / "metadata/untracked.json").write_text("{}")
        self.tool("choose_paper", "--metadata-root", str(self.metadata_root), "--seed", "untracked", ok=False)

    def test_metadata_code_checkout_must_also_be_clean_before_proposal(self):
        from qatlib_metadata.store import MetadataStore
        root=self.metadata_root
        code=root/"code-marker.txt"
        valid=code.read_text()
        record=self.root/"record.json"
        paper=MetadataStore.open(root).paper("QuantumSearch05")
        source=self.root/"original.txt";source.write_text("Synthetic full source.")
        paper["source"]["sha256"]=hashlib.sha256(source.read_bytes()).hexdigest()
        record.write_text(json.dumps(paper))
        proposal=self.root/"proposal.json"
        arguments=("register_paper","--key","QuantumSearch05","--record",str(record),
                   "--metadata-root",str(root),"--registry",str(self.root/"missing.jsonl"),
                   "--proposal-out",str(proposal),"--source",str(source),"--source-scope","full")
        # A local Git exclude rule must not hide additional canonical data.
        with (root/".git/info/exclude").open("a") as handle:
            handle.write("\nmetadata/ignored-local.json\n")
        for mode in ("tracked","untracked","ignored_data"):
            with self.subTest(mode=mode):
                changed=code if mode=="tracked" else root/"extra.py" if mode=="untracked" else root/"metadata/ignored-local.json"
                changed.write_text("modified")
                selection=self.tool("choose_paper","--metadata-root",str(root),"--seed","dirty",ok=False)
                self.assertIn("tracked or untracked changes",selection.stderr)
                registration=self.tool(*arguments,ok=False)
                self.assertIn("tracked or untracked changes",registration.stderr)
                self.assertFalse(proposal.exists())
                if mode=="tracked":code.write_text(valid)
                else:changed.unlink()
        self.assertTrue(self.choose("--metadata-root",str(root),"--seed","clean")["seed"])

    def test_refresh_only_primary_library(self):
        self.write("Qatlib/Papers/QuantumSearch05/MainResults/Extra.lean", "module\n")
        self.tool("register_paper", "--refresh-imports-only")
        self.assertIn("public import Qatlib.Papers.QuantumSearch05.MainResults.Extra", (self.repo / "Qatlib.lean").read_text())
        self.assertFalse((self.repo / "verification").exists())
        self.assertEqual(self.tool("register_paper", "--refresh-imports-only").stdout, "")

    def test_pool_order_versions_mismatch_and_exhaustion(self):
        pool = self.root / "custom.txt"
        pool.write_text("quant-ph/0503205v3\n2102.00001v2\n2101.00001\n")
        first = self.choose("--metadata-root", str(self.metadata_root), "--pool", str(pool), "--seed", "x")
        self.assertEqual(first["eligible_count"], 2)
        receipt = self.root / "draw.json"
        receipt.write_text(json.dumps(first))
        pool.write_text("# same logical works\n2101.00001v1\nquant-ph/0503205\n2102.00001\n2101.00001\n")
        self.assertEqual(
            self.choose(
                "--metadata-root", str(self.metadata_root), "--pool", str(pool), "--replay", str(receipt)
            ),
            first,
        )
        pool.write_text("2101.00001\n")
        self.tool("choose_paper", "--metadata-root", str(self.metadata_root), "--pool", str(pool), "--replay", str(receipt), ok=False)
        self.tool("choose_paper", "--metadata-root", str(self.metadata_root), "--pool", str(pool), "--exclude", str(pool), ok=False)
        self.tool("choose_paper", "--metadata-root", str(self.metadata_root), "--replay", str(receipt), ok=False)
        self.tool(
            "choose_paper", "--metadata-root", str(self.metadata_root),
            "--revision", "no-such-revision", "--seed", "x", ok=False,
        )

    def test_proposal_requires_verified_complete_compiled_registry(self):
        from qatlib_metadata.declarations import FORMAT_VERSION
        from qatlib_metadata.store import MetadataStore

        paper = MetadataStore.open(self.metadata_root).paper("QuantumSearch05")
        paper["coverage_review"]["library_commit"] = self.base
        source = self.root / "source.txt"
        source.write_text("Synthetic complete source for fixture only.")
        paper["source"]["sha256"] = hashlib.sha256(source.read_bytes()).hexdigest()
        record = self.root / "QuantumSearch05.json"
        record.write_text(json.dumps(paper, indent=2, ensure_ascii=False) + "\n")
        registry_path = self.root / "declarations.jsonl"
        registry_path.write_text("")
        sidecar = self.root / "declarations.manifest.json"
        sidecar.write_text(json.dumps({
            "format": FORMAT_VERSION,
            "namespace": "Qatlib",
            "commit": self.base,
            "toolchain": "lean",
            "declaration_count": 0,
            "declarations_file": registry_path.name,
            "declarations_sha256": hashlib.sha256(b"").hexdigest(),
            "modules": [],
            "excluded_modules": [],
        }, indent=2) + "\n")
        proposal = self.root / "proposal.json"
        self.tool(
            "register_paper", "--key", "QuantumSearch05", "--record", str(record),
            "--metadata-root", str(self.metadata_root), "--registry", str(registry_path),
            "--proposal-out", str(proposal), "--source", str(source), "--source-scope", "full", ok=False,
        )
        self.assertFalse(proposal.exists())

    def test_proposal_rejects_abstract_and_mismatched_source_before_registry(self):
        from qatlib_metadata.store import MetadataStore
        record = self.root / "paper.json"
        paper = MetadataStore.open(self.metadata_root).paper("QuantumSearch05")
        source = self.root / "original.txt"
        source.write_text("Synthetic source.")
        record.write_text(json.dumps(paper))
        proposal = self.root / "proposal.json"
        args = ("register_paper", "--key", "QuantumSearch05", "--record", str(record),
                "--metadata-root", str(self.metadata_root), "--registry", str(self.root / "missing.jsonl"),
                "--proposal-out", str(proposal), "--source", str(source))
        self.assertIn("Complete fixed original", self.tool(*args, "--source-scope", "abstract", ok=False).stderr)
        self.assertIn("Fixed source bytes differ", self.tool(*args, "--source-scope", "full", ok=False).stderr)
        paper["source"]["sha256"] = hashlib.sha256(source.read_bytes()).hexdigest()
        paper["source"]["supplements"] = [{"url": "https://example.org/supp.pdf", "sha256": "0" * 64}]
        record.write_text(json.dumps(paper))
        self.assertIn("Fixed source supplements differ", self.tool(*args, "--source-scope", "full", ok=False).stderr)
        self.assertFalse(proposal.exists())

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
        temporary_consumer = self.root / "NewConsumer.lean"
        temporary_consumer.write_text("module NewConsumer\n")
        self.write("Qatlib/Papers/New/Estimate.lean", "module edited\n")
        self.commit("add estimate")
        submit(UPSTREAM, ok=False)
        submit("contributor/unrelated", ok=False)
        first = json.loads(submit(extra=("--tested-commit", self.git("rev-parse", "HEAD"))).stdout)
        self.assertEqual(
            self.git("--git-dir", str(self.fork), "rev-parse", "paper/new-estimate"), first["pushed_commit"]
        )
        temporary_consumer = self.root / "NewConsumer.lean"
        temporary_consumer.write_text("module NewConsumer\n")
        self.assertTrue(temporary_consumer.is_file())
        second = first
        submit(ok=False, extra=("--tested-commit", self.base))
        committed = json.loads(submit(extra=("--tested-commit", first["pushed_commit"])).stdout)
        self.assertEqual(committed["url"], first["url"])
        self.assertEqual(committed["pushed_commit"], second["pushed_commit"])
        self.assertEqual(first["url"], second["url"])
        self.assertEqual(second["pushed_commit"], self.git("rev-parse", "HEAD"))
        prs = json.loads(state.read_text())
        self.assertEqual(len(prs), 1)
        self.assertEqual(prs[0]["body"], body.read_text())
        self.assertEqual(
            self.git("--git-dir", str(self.upstream), "show-ref"),
            self.git("rev-parse", "main") + " refs/heads/main",
        )
        self.assertEqual(
            self.git("--git-dir", str(self.fork), "rev-parse", "main"),
            self.git("rev-parse", "main"),
        )


if __name__ == "__main__":
    unittest.main()
