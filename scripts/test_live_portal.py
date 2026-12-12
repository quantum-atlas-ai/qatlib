"""Publication contracts for a remote-Metadata, source-only portal."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import tempfile
import subprocess
import unittest
from urllib.parse import urlsplit

from portal_revisions import eligible_revisions, is_portal_path, is_pair_compatible_path
from build_live_portal import read_pinned_indexes, rewrite_docgen_links, source_inventory, verify_portal_routes


class LivePortalTests(unittest.TestCase):
    def test_indexes_are_exact_and_no_fallback(self):
        with tempfile.TemporaryDirectory() as temp:
            root=Path(temp)
            public="1"*40; meta="2"*40
            data={"manifest.json":{"schema_version":4,"libraries":[{"namespace":"Qatlib","commit":public}]},
                  "papers.json":{"P":{}},"units.json":{"U":{}},"theorems.json":{"count":3}}
            receipt={"metadata_commit":meta,"public_commit":public,"files":{}}
            for name,value in data.items():
                raw=json.dumps(value).encode()
                (root/name).write_bytes(raw); receipt["files"]["metadata/"+name]=hashlib.sha256(raw).hexdigest()
            self.assertEqual(read_pinned_indexes(receipt,"https://example.test/",root),data)
            (root/"papers.json").write_text("{}")
            with self.assertRaisesRegex(ValueError,"hash mismatch"):
                read_pinned_indexes(receipt,"https://example.test/",root)

    def test_existing_api_links_use_exact_github_source(self):
        doc='<a href="./docs/Qatlib/Foo.html#x">API</a><form action="../docs/search.html"></form><a href="dependencies.html">Graph</a><a href="modules.html#layer=Papers">Papers</a><a href="modules.html#layer=Concepts">Concepts</a>'
        result=rewrite_docgen_links(doc,prefix="../",locale="en/",repository="org/qatlib",revision="a"*40)
        self.assertIn("https://github.com/org/qatlib/blob/"+"a"*40+"/Qatlib/Foo.lean",result)
        self.assertIn('action="../en/papers.html"',result)
        self.assertIn('href="../en/units.html"',result)
        self.assertNotIn('docs/search.html',result)
        self.assertIn('href="../en/papers.html"',result)
        self.assertIn('href="../en/units.html?level=Concepts"',result)

    def test_reviewed_engineering_paths_preserve_pair_but_not_portal_only_status(self):
        self.assertTrue(is_pair_compatible_path(".github/workflows/build.yml"))
        self.assertTrue(is_pair_compatible_path("scripts/public_receipt.py"))
        self.assertFalse(is_portal_path(".github/workflows/build.yml"))
        for path in ("Qatlib/Papers/X/Main.lean","scripts/audit.lean","lean-toolchain",
                     "lake-manifest.json","lakefile.toml","unknown.py"):
            self.assertFalse(is_pair_compatible_path(path))

    def test_source_inventory_does_not_parse_lean(self):
        with tempfile.TemporaryDirectory() as temp:
            root=Path(temp)
            subprocess.run(["git","init","-q",str(root)],check=True)
            for f in ["Qatlib/Papers/P/Main.lean","Qatlib/Concepts/U/Basic.lean","Qatlib/Concepts/U/Other.lean","Qatlib/Foundations/F/Basic.lean"]:
                p=root/f;p.parent.mkdir(parents=True,exist_ok=True);p.write_text("not parsed by Pages")
            subprocess.run(["git","-C",str(root),"add","Qatlib"],check=True)
            subprocess.run(["git","-C",str(root),"-c","user.name=Test","-c","user.email=test@example.org","commit","-qm","inventory"],check=True)
            data=source_inventory(root,"HEAD")
            self.assertEqual(data["total_modules"],4)
            self.assertEqual(data["layers"]["Concepts"],{"module_count":2,"dir_count":1})

    def test_route_checker_checks_every_internal_destination(self):
        with tempfile.TemporaryDirectory() as temp:
            root=Path(temp);(root/"papers/P").mkdir(parents=True)
            (root/"index.html").write_text('<a href="./papers/P/#c001">Paper</a>')
            (root/"papers/P/index.html").write_text('<a href="../../index.html">Home</a>')
            self.assertEqual(verify_portal_routes(root),[])
            (root/"papers/P/index.html").write_text('<a href="../missing/">Bad</a>')
            self.assertEqual(len(verify_portal_routes(root)),1)

    def test_portal_paths_fail_closed(self):
        for path in ("README.md", "docs/architecture.md", "scripts/site/metadata-reader.css",
                     "scripts/build_live_portal.py", ".github/workflows/docs.yml",
                     "Qatlib/README.md", "Qatlib/Papers/Foo/README.md"):
            self.assertTrue(is_portal_path(path), path)
        for path in ("Qatlib/Foo.lean", "Qatlib.lean", "lean-toolchain", "lake-manifest.json",
                     "lakefile.toml", "scripts/Audit.lean", "docs/example.lean",
                     "docs/references.bib", ".github/workflows/build.yml", "unknown.py"):
            self.assertFalse(is_portal_path(path), path)

    def test_eligible_history_stops_at_math_even_if_reverted(self):
        with tempfile.TemporaryDirectory() as temp:
            root=Path(temp)
            def git(*args):
                return subprocess.check_output(["git", "-C", str(root), *args], text=True).strip()
            git("init", "-q")
            git("config", "user.name", "Test")
            git("config", "user.email", "test@example.org")
            def commit(name, content):
                (root/name).write_text(content)
                git("add", name)
                git("commit", "-qm", name)
                return git("rev-parse", "HEAD")
            (root/"Qatlib").mkdir()
            (root/"Qatlib/README.md").write_text("generated directory index")
            git("add", "Qatlib/README.md")
            math=commit("Qatlib.lean", "math")
            git("rm", "Qatlib/README.md")
            docs1=commit("README.md", "docs")
            docs2=commit("README.md", "docs 2")
            self.assertEqual(list(eligible_revisions(root)), [docs2, docs1, math])
            (root/"scripts").mkdir()
            engineering=commit("scripts/public_receipt.py", "verification only")
            self.assertEqual(list(eligible_revisions(root)), [engineering, docs2, docs1, math])
            unknown=commit("unknown.py","not reviewed")
            self.assertEqual(list(eligible_revisions(root)), [unknown])
            commit("Qatlib.lean", "changed")
            reverted=commit("Qatlib.lean", "math")
            docs3=commit("README.md", "docs 3")
            self.assertEqual(list(eligible_revisions(root)), [docs3, reverted])
            git("mv", "Qatlib.lean", "README.en.md")
            git("commit", "-qm", "rename math to docs")
            self.assertEqual(list(eligible_revisions(root)), [git("rev-parse", "HEAD")])

    def test_deployment_is_not_a_docgen_build(self):
        workflow=(Path(__file__).resolve().parents[1]/".github/workflows/docs.yml").read_text()
        self.assertIn("metadata-pair-finalized",workflow)
        self.assertIn('git ls-remote',workflow)
        self.assertIn("build_live_portal.py",workflow)
        for old in ("build_docs.sh","docs_cache.py","lake build","doc-gen4","LAKE_CACHE_KEY","workflow_run:"):
            self.assertNotIn(old,workflow)
        lint=(Path(__file__).resolve().parents[1]/".github/workflows/lint.yml").read_text()
        self.assertIn("test_build_contracts.py",lint)
        for old in ("test_docs_pipeline.py","test_dependency_graph.py","doc-gen4"):
            self.assertNotIn(old,lint)


@unittest.skipUnless(importlib.util.find_spec("playwright"), "Requires Playwright and Chromium")
class CoverageBrowserTests(unittest.TestCase):
    """Run the live reader offline with different key orders in the two projections."""

    def test_bilingual_catalog_filters_and_evidence(self):
        from playwright.sync_api import sync_playwright

        script = Path(__file__).parent / "site/metadata-live-reader.js"
        grades = {"circuit": "D", "resource": "not_applicable", "asymptotic": "C-", "math": "B+"}
        paper = {
            "id": "P", "title": "Example", "authors": [], "year": "2026", "source": {},
            "claims": [], "supplemental_results": [], "errata": [], "theorem_bindings": [],
            "coverage_claims": {
                "resource": {"rank": "not_applicable", "reason": "No resource target."},
                "math": {"rank": "B+", "target": "Full theorem", "boundary": "Remaining gap",
                         "covered_by": [{"fqn": "P.first", "note": "Finite case"}, {"fqn": "P.second"}]},
                "circuit": {"rank": "D", "target": "Circuit", "boundary": "Open"},
                "asymptotic": {"rank": "C-", "target": "Bound", "boundary": "Restricted",
                               "covered_by": [{"fqn": "P.second"}]},
            },
        }
        data = {
            "manifest.json": {"schema_version": 4, "libraries": [{"namespace": "Qatlib", "commit": "rev"}]},
            "units.json": {}, "domains.json": {},
            "papers.json": {"P": dict(title="Example", year="2026", claims=0, theorems=2, supplemental_results=0)},
            "reader/catalog.json": {"papers": [{"id": "P", "grades": grades}]},
            "papers/P.json": paper,
            "reader/papers/P.json": {"id": "P", "theorems": [
                {"fqn": "P.first", "note": "First result"}, {"fqn": "P.second", "note": "Second result"}]},
        }
        with sync_playwright() as p:
            browser = p.chromium.launch(executable_path=os.environ.get("CHROME_EXECUTABLE"))
            for lang, labels in (
                ("en", ["Mathematical content", "Asymptotic bounds", "Circuit realization", "Resource estimates"]),
                ("zh", ["数学内容", "渐近复杂度", "电路实现", "资源开销"]),
            ):
                page = browser.new_page()
                page.route("https://example.test/**", lambda r: r.fulfill(json=data[urlsplit(r.request.url).path[1:]]))
                for kind in ("papers", "paper"):
                    page.set_content(f'<html lang="{lang}"><base href="https://example.test/">'
                                     f'<main data-live-reader="{kind}" data-reader-id="P" data-locale-root="./" '
                                     'data-metadata-base="./" data-public-commit="rev"></main></html>')
                    page.add_script_tag(path=script)
                    page.locator("[data-reader-ready]").wait_for()
                    self.assertEqual(page.locator("[data-dimension] :is(dt,h3)").all_text_contents(), labels)
                    self.assertEqual(page.locator(".mr-grade").all_text_contents(), ["B+", "C-", "D", "N/A"])
                    self.assertNotIn("not_applicable", page.locator("main").text_content())
                    if kind == "papers":
                        self.assertEqual(page.locator('[data-reader-filter="dimension"] option').all_text_contents()[1:], labels)
                        self.assertEqual(page.locator('option[value="not_applicable"]').text_content(), "N/A")
                        for dim, grade, visible in (
                            ("math", "band:B", True), ("math", "B", False), ("math", "B+", True),
                            ("asymptotic", "B+", False), ("asymptotic", "band:C", True),
                            ("circuit", "D", True), ("circuit", "not_applicable", False),
                            ("resource", "not_applicable", True), ("", "C-", True),
                        ):
                            page.locator('[data-reader-filter="dimension"]').select_option(dim)
                            page.locator('[data-reader-filter="grade"]').select_option(grade)
                            self.assertEqual(page.locator("[data-reader-item]").is_visible(), visible, (lang, dim, grade))
                card = page.locator('[data-dimension="math"]')
                text = card.text_content()
                order = [text.index(s) for s in ("Finite case", "P.first", "Full theorem", "Remaining gap", "P.second")]
                self.assertEqual(order, sorted(order))
                self.assertEqual(card.locator("details .mr-fqn-link").all_text_contents(), ["P.first", "P.second"])
                self.assertIn("No resource target.", page.locator('[data-dimension="resource"]').inner_text())
                page.close()
            browser.close()


if __name__=="__main__":unittest.main()
