#!/usr/bin/env python3
# Copyright (c) 2026 Qatlib Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Regression tests for release provenance, bibliographic identity and evidence."""
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
import zipfile

import build_site
from paper_index import arxiv_reference, load_graph, package_intake, project_catalog, public_registry, release_revision


class PaperExplorerTests(unittest.TestCase):
    def test_pinned_public_export_checks_fields_and_source_modules(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            metadata = root / "metadata"
            metadata.mkdir()
            module = "Qatlib/Papers/Source/Result.lean"
            source = root / module
            source.parent.mkdir(parents=True)
            source.touch()
            row = {"title": "Source", "year": "2024", "authors": ["A"], "modules": [module]}
            def write(record):
                data = json.dumps({"Source": record}).encode()
                (metadata / "papers.json").write_bytes(data)
                (metadata / "source.json").write_text(json.dumps({
                    "revision": "a" * 40, "sha256": hashlib.sha256(data).hexdigest()}))
            write(row)
            self.assertEqual(public_registry(root)[0], {"Source": row})
            write({**row, "private_notes": "internal"})
            with self.assertRaisesRegex(ValueError, "Unexpected public bibliography fields"):
                public_registry(root)
            write({**row, "modules": ["Qatlib/Papers/Source/Missing.lean"]})
            with self.assertRaisesRegex(ValueError, "Missing public Lean module"):
                public_registry(root)

    def test_projection_preserves_reference_without_promoting_transitive_or_textual_matches(self):
        modules = [
            ["Qatlib/Papers/P/Main", 0], ["Qatlib/Concepts/A/Main", 1],
            ["Qatlib/Concepts/B/Main", 2], ["Qatlib/Foundations/C/Main", 3],
        ]
        graph = {"version": 1, "modules": modules, "nodes": [
            ["P.result", 0, [1, 2, 4]], ["A.first", 1, [2, 3]], ["A.second", 1, []],
            ["B.fact", 2, []], ["C.fact", 3, []],
        ]}
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "graph.gz"
            path.write_bytes(gzip.compress(json.dumps(graph).encode(), mtime=0))
            idx = project_catalog({"P": {"title": "B"}, "NoEdges": {}}, load_graph(path), path, "abc",
                                  modules_info=[{"path": "Qatlib/Papers/P/Main.lean",
                                                 "declarations": [{"fqn": "P.result", "line": 17}]}])
            self.assertEqual(idx["revision"], "abc")
            self.assertEqual(idx["graphSha256"], hashlib.sha256(path.read_bytes()).hexdigest())
            self.assertEqual(idx["papers"]["P"]["concepts"], {"A": {"count": 2,
                "from": ["P.result", modules[0][0], 17], "to": ["A.first", modules[1][0], None]}})
            self.assertEqual(set(idx["concepts"]["A"]), {"B"})
            self.assertEqual(idx["papers"]["NoEdges"]["concepts"], {})

    def test_reference_keys_and_versioned_arxiv_ids_remain_distinct(self):
        bib = [{"key": "Author2020", "eprint": "2001.00001", "raw_bibtex": "raw",
                "section_id": "01", "title": "Cited title"}]
        identity = {"arxiv_id": "2001.00001", "arxiv_version_used": "v3", "authors": ["A", "B"],
                    "title": "Catalog title", "year": "2020"}
        records = build_site.build_panel_papers(bib, {"units": []}, {}, {"Unit20": identity})
        by_key = {p["key"]: p for p in records}
        self.assertEqual(by_key["Unit20"]["eprint"], "2001.00001v3")
        self.assertEqual(by_key["Unit20"]["cite_key"], "Author2020")
        self.assertEqual(by_key["Author2020"]["evidence_id"], "Unit20")
        self.assertFalse(by_key["Author2020"].get("in_catalog"))
        self.assertEqual(by_key["Unit20"]["authors"], "A, B")
        self.assertEqual(arxiv_reference(dict(identity, arxiv_version_used="2")), "2001.00001v2")
        ambiguous = build_site.build_panel_papers(bib, {"units": []}, {},
                                                 {"Unit20": identity, "Other": identity})
        self.assertNotIn("evidence_id", next(p for p in ambiguous if p["key"] == "Author2020"))
        for lang, root in (("zh","./"), ("en","../")):
            page = build_site.build_papers_explorer_body(lang=lang, root_prefix=root, bib_entries=bib,
                                                       bib_sections=[], panel_papers=records, intake_anchor=True)
            self.assertIn("contributing.html#paper-intake", page)
            self.assertIn("references.html#ref_Author2020", page)
            self.assertNotIn("references.html#ref_Unit20", page)
            self.assertIn("Catalog title", page)
            self.assertIn("Cited title", page)
            self.assertIn('data-paper-id="Unit20"', page)
            self.assertIn("2001.00001v3", page)

    def test_portable_skill_contains_the_same_files_and_bytes_as_the_guide_links(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            skill = root / ".agents/skills/qatlib-public-paper-intake"
            (skill / "scripts").mkdir(parents=True)
            (skill / "SKILL.md").write_text("Run scripts/choose.py")
            (skill / "scripts/choose.py").write_text("print('paper')")
            out = root / "out"
            filename = package_intake(root, out, None)
            with zipfile.ZipFile(out / filename) as zipped:
                self.assertEqual(set(zipped.namelist()), {
                    skill.name + "/SKILL.md", skill.name + "/scripts/choose.py"})
                for name in zipped.namelist():
                    self.assertEqual(zipped.read(name), (out / "assets/skills" / name).read_bytes())
            first = (out / filename).read_bytes()
            package_intake(root, out, None)
            self.assertEqual((out / filename).read_bytes(), first)

    def test_clean_release_revision_and_skill_path(self):
        with tempfile.TemporaryDirectory() as temp:
            repo = Path(temp)
            def git(*args):
                return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()
            git("init", "-q"); git("config", "user.name", "Test"); git("config", "user.email", "test@example.org")
            (repo / "metadata").mkdir()
            path = repo / "metadata/papers.json"; path.write_text("{}")
            git("add", "."); git("commit", "-qm", "catalog")
            head = git("rev-parse", "HEAD")
            self.assertEqual(release_revision(repo, head), head)
            with self.assertRaises(ValueError):
                release_revision(repo, "0"*40)
            path.write_text('{"Paper":{}}')
            with self.assertRaisesRegex(ValueError, "differ"):
                release_revision(repo, head)
        skill = ".agents/skills/qatlib-public-paper-intake/SKILL.md"
        self.assertEqual(build_site.rewrite_repo_href("./"+skill, "CONTRIBUTING.en.md", "en", "../"),
                         "../assets/skills/qatlib-public-paper-intake/SKILL.md")
        workflow = (Path(__file__).resolve().parents[1] / ".github/workflows/docs.yml").read_text()
        for trigger in ["metadata/papers.json", "metadata/source.json", ".agents/skills/qatlib-public-paper-intake/**",
                        "CONTRIBUTING*", "scripts/paper_index.py", "scripts/test_public_paper_intake.py"]:
            self.assertIn(f"- '{trigger}'", workflow)
        self.assertIn('--revision "$TARGET_SHA"', workflow)


if __name__ == "__main__":
    unittest.main()
