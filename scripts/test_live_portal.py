"""Publication contracts for a remote-Metadata, source-only portal."""
import hashlib
import json
from pathlib import Path
import tempfile
import subprocess
import unittest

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


if __name__=="__main__":unittest.main()
