#!/usr/bin/env python3
# Copyright (c) 2026 Qatlib Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Regression tests for release provenance, bibliographic identity and evidence."""
import gzip
import os
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
import zipfile

import build_site
import paper_index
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
        for trigger in [".agents/skills/qatlib-public-paper-intake/**",
                        "CONTRIBUTING*", "scripts/build_live_portal.py", "scripts/site/**"]:
            self.assertIn(f"- '{trigger}'", workflow)
        self.assertIn("metadata-pair-finalized", workflow)
        self.assertIn("git ls-remote", workflow)
        self.assertNotIn("- 'metadata/papers.json'", workflow)
        self.assertNotIn("- 'metadata/source.json'", workflow)


class MetadataV4ReaderTests(unittest.TestCase):
    """Site-side contract tests using the design fixture and shared receipt verifier."""

    DESIGN = Path(__file__).parent / "testdata/metadata-v4/metadata"
    PACKAGE = Path(os.environ["QATLIB_METADATA_PACKAGE"]) if "QATLIB_METADATA_PACKAGE" in os.environ else None

    def paired_fixture(self, root: Path):
        package = self.PACKAGE
        if package is not None:
            sys.path.insert(0, str(package))
        from qatlib_metadata.export import canonical_bytes, verify_export_receipt

        output = root / "public"
        for relative in ("metadata/papers", "metadata/units/Concepts", "metadata/units/Foundations"):
            (output / relative).mkdir(parents=True)
        for name in ("manifest.json", "domains.json", "papers.json", "units.json", "theorems.json"):
            shutil.copy2(self.DESIGN / name, output / "metadata" / name)
        for path in self.DESIGN.glob("papers/*.json"):
            shutil.copy2(path, output / "metadata/papers" / path.name)
        for path in self.DESIGN.glob("units/*/*.json"):
            shutil.copy2(path, output / "metadata/units" / path.parent.name / path.name)
        manifest = json.loads((output / "metadata/manifest.json").read_text())
        manifest["libraries"][0]["commit"] = "b" * 40
        manifest["transition_sha256"] = hashlib.sha256(b"reader fixture transition").hexdigest()
        (output / "metadata/manifest.json").write_text(json.dumps(manifest) + "\n")
        view = {
            "schema_version": 4,
            "manifest": json.loads((output / "metadata/manifest.json").read_text()),
            "domains": json.loads((output / "metadata/domains.json").read_text()),
            "papers": {path.stem: json.loads(path.read_text())
                       for path in (output / "metadata/papers").glob("*.json")},
            "papers_index": json.loads((output / "metadata/papers.json").read_text()),
            "units_index": json.loads((output / "metadata/units.json").read_text()),
        }
        (output / "reader-view.json").write_bytes(canonical_bytes(view))
        files = {path.relative_to(output).as_posix(): path.read_bytes()
                 for path in output.rglob("*") if path.is_file()}
        listing = "".join(f"{hashlib.sha256(files[name]).hexdigest()}  {name}\n"
                          for name in sorted(files)).encode("ascii")
        (output / "SHA256SUMS").write_bytes(listing)
        files["SHA256SUMS"] = listing
        import qatlib_metadata.export as shared_export
        pairing = {
            "format": "qatlib-metadata-release-pairing", "format_version": 1, "schema_version": 4,
            "output": output.name, "metadata_commit": "a" * 40, "public_commit": "b" * 40,
            "declarations_sha256": "c" * 64,
            "transition_sha256": manifest["transition_sha256"],
            "tree_sha256": shared_export._tree_digest(files),
            "files": {name: hashlib.sha256(data).hexdigest() for name, data in sorted(files.items())},
        }
        receipt = root / "public.receipt.json"
        receipt.write_bytes(canonical_bytes(pairing))
        verify_export_receipt(receipt)
        return receipt, output

    def test_receipt_and_inventory_fail_closed(self):
        with tempfile.TemporaryDirectory() as temporary:
            receipt, output = self.paired_fixture(Path(temporary))
            loaded = paper_index.metadata_v4_view(receipt, self.PACKAGE)
            self.assertEqual(sorted(loaded["view"]["papers"]), ["QuantumSearch05"])
            paper = loaded["view"]["papers"]["QuantumSearch05"]
            self.assertEqual(paper["theorem_bindings"][2]["supplemental"], "s001")
            self.assertEqual(paper["claims"][4]["id"], "c005")
            self.assertEqual(paper["theorem_bindings"][-1]["claims"], [])
            (output / "metadata/papers/QuantumSearch05.json").unlink()
            with self.assertRaisesRegex(ValueError, "paired file is missing"):
                paper_index.metadata_v4_view(receipt, self.PACKAGE)

    def test_receipt_digest_failure_uses_shared_verifier(self):
        with tempfile.TemporaryDirectory() as temporary:
            receipt, output = self.paired_fixture(Path(temporary))
            (output / "metadata/papers.json").write_text("{}\n")
            with self.assertRaisesRegex(ValueError, "digest mismatch"):
                paper_index.metadata_v4_view(receipt, self.PACKAGE)

    def test_pages_reconcile_and_resolve_real_links(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            receipt, _ = self.paired_fixture(root)
            loaded = paper_index.metadata_v4_view(receipt, self.PACKAGE)
            out = root / "site"
            result = build_site.write_metadata_v4_pages(
                out, loaded, lang="zh", repository="quantum-atlas-ai/qatlib", revision="b" * 40)
            self.assertEqual((result["papers"], result["units"], result["theorems"]), (1, 2, 6))
            paper_page = (out / "papers/QuantumSearch05/index.html").read_text()
            self.assertIn('data-grade="B"', paper_page)
            self.assertIn('id="c005"', paper_page)
            self.assertIn("No linked declaration.", paper_page)
            self.assertIn('id="s001"', paper_page)
            self.assertIn('id="e001"', paper_page)
            self.assertIn('data-theorem-fqn="Qatlib.Papers.QuantumSearch05.MainResults.iterate_failure"', paper_page)
            self.assertIn("data-theorem-detail", paper_page)
            self.assertIn('class="mr-theorem-note"', paper_page)
            self.assertIn('data-theorem-relation="claim" href="#c001"', paper_page)
            self.assertIn('data-theorem-relation="supp" href="#s001"', paper_page)
            self.assertIn('Supplemental Result s001', paper_page)
            self.assertIn('data-theorem-note-source=', paper_page)

            self.assertTrue((out / "metadata-v4/theorems.json").is_file())
            self.assertIn("../../docs/Qatlib/Papers/QuantumSearch05/MainResults/Basic.html#", paper_page)
            self.assertEqual(
                {path.parent.name for path in (out / "papers").glob("*/index.html")},
                set(loaded["view"]["papers_index"]))
            self.assertEqual(
                {path.parent.name for path in (out / "units").glob("*/*/index.html")},
                set(loaded["view"]["units_index"]))

    def test_compact_long_note_remains_disclosable(self):
        fqn="Qatlib.Papers.QuantumSearch05.MainResults.iterate_failure"
        note="A long source docstring. " * 20
        theorem={"file":"Qatlib/Papers/QuantumSearch05/MainResults/Basic.lean","module":"Qatlib.Papers.QuantumSearch05.MainResults.Basic","statement":"theorem iterate_failure : True","note":note,"note_source":"docstring","paper_links":[]}
        card=build_site._metadata_theorem_card(fqn,theorem,api_prefix="../../docs/",repository=None,revision=None,paper_prefix="../",paper_id="QuantumSearch05")
        self.assertIn('data-note-truncated="true"',card)
        self.assertIn('…',card)
        self.assertNotIn(note,card)
        self.assertIn('No linked Paper Claim or Supplemental Result',card)
    def test_na_and_localized_navigation(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            receipt, _ = self.paired_fixture(root)
            loaded = paper_index.metadata_v4_view(receipt, self.PACKAGE)
            paper = loaded["view"]["papers"]["QuantumSearch05"]
            paper["coverage_claims"]["resource"] = {"rank": "not_applicable", "reason": "No applicable claim"}
            for row in paper["errata"]: row.pop("repair", None)
            out = root / "site"
            for lang in ("zh", "en"):
                build_site.write_metadata_v4_pages(out, loaded, lang=lang, repository="quantum-atlas-ai/qatlib", revision="b" * 40)
            self.assertIn('data-grade="N/A"', (out / "papers/QuantumSearch05/index.html").read_text())
            self.assertIn('href="papers/QuantumSearch05/"', (out / "en/papers.html").read_text())
            self.assertIn('href="../../../assets/metadata-reader.css"', (out / "en/papers/QuantumSearch05/index.html").read_text())
            self.assertIn('href="../../../units.html"', (out / "units/Concepts/HhlErrorBridge/index.html").read_text())


if __name__ == "__main__":
    unittest.main()
