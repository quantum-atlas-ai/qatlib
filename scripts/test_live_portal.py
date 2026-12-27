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
    def test_only_historical_external_coverage_with_no_local_evidence(self):
        from build_live_portal import external_coverage
        providers = {"Other.result": ["QatlibOther", "Other", "Other.result"]}
        old = {"rank": "C-", "covered_by": [{"fqn": "Other.result"}]}
        partial = {"rank": "C", "covered_by": [*old["covered_by"], {"fqn": "Here.result"}]}
        source = {"coverage_claims": {"math": old, "resource": partial, "circuit": old, "asymptotic": old}}
        local = {"math": {"rank": "D"}, "resource": {"rank": "D"},
                 "circuit": {"rank": "C"}, "asymptotic": {"rank": "D", "covered_by": [{"fqn": "Here.result"}]}}
        self.assertEqual(external_coverage(source, local, providers),
                         {"math": {"rank": "C-", "witnesses": ["Other.result"]}})
        self.assertEqual(external_coverage(source, local, {}), {})

    def test_compatibility_imports_require_the_paired_destination(self):
        from build_live_portal import attach_retained_modules
        routes = {"PaperA": dict(repository="QatlibExample", paper="A")}
        pin = dict(repository="quantum-atlas-ai/QatlibExample", paper="A",
                   retained_modules={"Qatlib.Papers.PaperA.Bridge": "b"*64})
        attach_retained_modules(routes, {"PaperA": pin})
        self.assertEqual(routes["PaperA"]["retained"], ["Qatlib.Papers.PaperA.Bridge"])
        for invalid in (dict(pin, paper="B"), dict(pin, repository="other/QatlibExample"),
                        dict(pin, retained_modules={"Qatlib.Papers.PaperB.Bridge": "c"*64})):
            with self.assertRaises(ValueError):
                attach_retained_modules(routes, {"PaperA": invalid})
        with self.assertRaises(ValueError):
            attach_retained_modules({}, {"PaperA": pin})

    def test_refresh_binds_transfer_to_committed_archive(self):
        from build_live_portal import refresh_source, resolve_transfers
        from unittest.mock import patch
        name = "QatlibExample"
        public, metadata = "1"*40, "2"*40
        pair = dict(public_commit=public, metadata_commit=metadata, lean_toolchain="tc", package={"version":"1"})
        url = "https://github.com/quantum-atlas-ai/qatlib.git"
        old = b'{"id":"Before"}'
        digest = hashlib.sha256(old).hexdigest()
        table = {"Before": dict(repository=name, paper="After", claims=["c001"], supplemental_results=[],
                                errata=["e001"], source_sha256="a"*64, archive_sha256=digest)}
        with tempfile.TemporaryDirectory() as folder, patch("build_live_portal.transfer_table",return_value=table):
            repo = Path(folder)
            registry = repo/"registry.json"
            registry.write_text(json.dumps({name:dict(en="Example",zh="示例")}))
            def git(*args):
                return subprocess.check_output(["git","-C",repo,*args],text=True).strip()
            def save(path, obj):
                file = repo/path
                file.parent.mkdir(exist_ok=True,parents=True)
                file.write_text(json.dumps(obj))
            def commit():
                git("add","metadata","workflow","lean-toolchain","lakefile.toml","lake-manifest.json")
                git("-c","user.name=Tester","-c","user.email=test@example.org","commit","-qm","data")
                return git("rev-parse","HEAD")
            git("init","-q")
            (repo/"lean-toolchain").write_text("tc")
            (repo/"lakefile.toml").write_text(f'name = "{name}"\n[[require]]\nname = "Qatlib"\ngit = "{url}"\nrev = "{public}"')
            save("lake-manifest.json",dict(name=name,packages=[dict(inherited=False,url=url,rev=public,name="Qatlib")]))
            save("workflow/baseline.json",dict(qatlib=public,reference_metadata=dict(
                commit=metadata, tag="v1",repository="quantum-atlas-ai/qatlib-metadata")))
            save("metadata/papers.json",{"After":dict(theorems=1)})
            save("metadata/reader/catalog.json",dict(schema_version=4,papers=[dict(id="After")]))
            save("metadata/reader/papers/After.json",dict(id="After"))
            save("metadata/papers/After.json",dict(id="After", source={"sha256":"a"*64},
                 claims=[{"id":"c001"}],supplemental_results=[],theorem_bindings=[],
                 errata=[dict(id="e001",assessment={"status":"documented"})]))
            archive = repo/"workflow/qatlib-transfer/v2026.12.10/papers/Before.json"
            archive.parent.mkdir(parents=True)
            archive.write_bytes(old)
            code = commit()
            save("metadata/manifest.json",dict(schema_version=4,libraries=[
                dict(namespace=name,commit=code,repository="quantum-atlas-ai/"+name,lean_toolchain="tc")]))
            refresh_source(name,repo,pair,registry,tag="v2026.12.1",revision=commit())
            candidate = registry.read_bytes()
            self.assertEqual(resolve_transfers(json.loads(candidate), [], table)["Before"]["paper"], "After")
            archive.write_bytes(old+b" ")
            with self.assertRaisesRegex(ValueError, "original record"):
                refresh_source(name,repo,pair,registry,tag="v2026.12.2",revision=commit())
            self.assertEqual(registry.read_bytes(),candidate)

    def test_transfer_plan_has_one_destination_per_historical_record(self):
        from build_live_portal import transfer_table, incoming_transfers, transfer_receipt, resolve_transfers, SOURCE_INDEX
        plan = transfer_table()
        sources = json.loads(SOURCE_INDEX.read_bytes())
        self.assertTrue(plan)
        self.assertEqual(resolve_transfers(sources, plan, plan), {})
        with self.assertRaisesRegex(ValueError, "Incomplete"):
            resolve_transfers(sources, [next(iter(plan))], plan)
        with self.assertRaisesRegex(ValueError, "receipt"):
            resolve_transfers({"Qatlib": sources["Qatlib"]}, [], plan)
        for repo in {x["repository"] for x in plan.values()}:
            row = sources[repo]
            row["tag"] = "v2026.12.2"
            incoming = incoming_transfers(repo, plan)
            row["transfer_receipt"] = transfer_receipt(row, incoming)
            for key, t in incoming.items():
                aliases = t.get("anchors", {})
                row["findings"][t["paper"]] = {aliases.get(e,e): "documented" for e in t["errata"]}
        routes = resolve_transfers(sources, [], plan)
        self.assertEqual(routes.keys(), plan.keys())
        missing = next(t for t in plan.values() if t["errata"])
        record = sources[missing["repository"]]
        del record["findings"][missing["paper"]]
        with self.assertRaisesRegex(ValueError, "finding"):
            resolve_transfers(sources, [], plan)
        record["revision"] = "0"*40
        with self.assertRaisesRegex(ValueError, "receipt"):
            resolve_transfers(sources, [], plan)

    def test_transfer_requires_original_edition_and_all_renumbered_evidence(self):
        from build_live_portal import check_received
        target = dict(paper="New", source_sha256="a"*64, claims=["c001"], errata=["e001"],
                      supplemental_results=["s001"], anchors={"c001":"c009", "e001":"e002", "Old.f":"New.f"})
        paper = dict(id="New", source={"sha256":"a"*64}, claims=[{"id":"c009"}], errata=[{"id":"e002"}],
                     supplemental_results=[{"id":"s001"}], theorem_bindings=[{"fqn":"New.f"}])
        check_received("Old", target, paper)
        for field in ("claims","errata","supplemental_results","theorem_bindings"):
            with self.assertRaises(ValueError):
                check_received("Old", target, dict(paper, **{field: []}))
        with self.assertRaisesRegex(ValueError, "identity"):
            check_received("Old", target, dict(paper, source={"sha256":"b"*64}))

    def test_home_topics_use_metadata_layer_and_source_release(self):
        from build_live_portal import home_branches
        units = {"U": {"level": "Foundations", "topic": "Information.Channels"},
                 "V": {"level": "Concepts", "topic": "Information.Channels"}}
        sources = {"Qatlib": {"en": "Core", "version": "v1", "count": 2},
                   "QatlibExample": {"en": "A & B", "version": "v1", "count": 1, "tag": "v2"}}
        tree = home_branches(units, sources, "en")
        self.assertIn('units.html?level=Foundations&amp;topic=Information.Channels', tree["foundations"])
        self.assertIn('units.html?level=Concepts&amp;topic=Information.Channels', tree["concepts"])
        self.assertIn('papers.html?repo=QatlibExample', tree["papers"])
        self.assertIn('A &amp; B', tree["papers"])
        self.assertIn('<small>v2</small>', tree["papers"])

    def test_refresh_guards_history_and_build_inputs(self):
        from build_live_portal import check_finding_keys, check_domain_lock
        previous = {"A": {"e001": "documented"}}
        check_finding_keys(previous, {"A": {"e001": "no_defect", "e002": "confirmed"}})
        for new in ({}, {"A": {"e002": "confirmed"}}):
            with self.assertRaisesRegex(ValueError, "missing errata"):
                check_finding_keys(previous, new)
        name = "QatlibExample"
        base = {"qatlib": "c", "lean": "tc", "reference_metadata": {
            "commit": "d", "tag": "v1", "repository": "quantum-atlas-ai/qatlib-metadata"}}
        pair = {"public_commit": "c", "metadata_commit": "d", "package": {"version": "1"},
                "lean_toolchain": "tc"}
        url = "https://github.com/quantum-atlas-ai/qatlib.git"
        lake = {"name": name, "require": [{"name": "Qatlib", "git": url, "rev": "c"}]}
        lock = {"name": name, "packages": [{"name": "Qatlib", "url": url, "rev": "c", "inherited": False}]}
        check_domain_lock(name, base, lake, lock, "tc", pair)
        for dep in ({"name": "QatlibOther", "inherited": True}, {"name": "Peer", "inherited": False}):
            with self.assertRaises(ValueError):
                check_domain_lock(name, base, lake, dict(lock, packages=lock["packages"]+[dep]), "tc", pair)
        with self.assertRaises(ValueError):
            check_domain_lock(name, base, lake, lock, "wrong", pair)
        with self.assertRaises(ValueError):
            check_domain_lock(name, base, lake, lock, "tc", dict(pair, metadata_commit="moved"))

    def test_refresh_relinquishes_findings_for_excluded_core_papers(self):
        from build_live_portal import refresh_source, publish_module_routes, publish_sources
        from unittest.mock import patch
        public = "1" * 40
        with tempfile.TemporaryDirectory() as folder, patch("build_live_portal.transfer_table", return_value={}):
            repo = Path(folder)
            registry = repo / "registry.json"
            def git(*args):
                return subprocess.check_output(["git", "-C", repo, *args], text=True).strip()
            def save(path, obj):
                file = repo / path
                file.parent.mkdir(exist_ok=True, parents=True)
                file.write_text(json.dumps(obj))
            def commit():
                git("add", "metadata")
                git("-c", "user.name=Tester", "-c", "user.email=test@example.org", "commit", "-qm", "meta")
                return git("rev-parse", "HEAD")
            git("init", "-q")
            save("metadata/papers.json", {"Kept": {"theorems": 1}})
            save("metadata/reader/catalog.json", {"schema_version": 4, "papers": [{"id": "Kept"}]})
            save("metadata/reader/papers/Kept.json", {"id": "Kept"})
            unit_path = "metadata/units/Concepts/Owner.json"
            unit_index = {"Owner": {"file": unit_path, "level": "Concepts"}}
            module = "Qatlib.Concepts.OtherTopic.AnotherDirectory.ProgramKit"
            save("metadata/units.json", unit_index)
            save(unit_path, {"id": "Owner", "level": "Concepts", "modules": [
                {"module": module, "file": module.replace(".", "/") + ".lean", "summary": "Private to view"}
            ]})
            (repo / "metadata/references.bib").write_text("@article{Test,\n  year = {2026}\n}\n")
            kept_raw = json.dumps({"id": "Kept", "source": {"sha256": "a" * 64}, "errata": []})
            (repo / "metadata/papers").mkdir(parents=True, exist_ok=True)
            (repo / "metadata/papers/Kept.json").write_text(kept_raw)
            save("metadata/manifest.json", {
                "schema_version": 4,
                "libraries": [{"namespace": "Qatlib", "commit": public,
                               "repository": "quantum-atlas-ai/qatlib", "lean_toolchain": "tc"}],
                "excluded_papers": {"Retired": "source_unavailable"},
            })
            rev_excluded = commit()
            pair_excluded = {"public_commit": public, "metadata_commit": rev_excluded,
                             "lean_toolchain": "tc", "package": {"version": "2026.12.15"},
                             "files": {p.relative_to(repo).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
                                       for p in (repo / "metadata").rglob("*") if p.is_file()}}
            initial = {"Qatlib": {"en": "Core", "zh": "主库",
                                  "findings": {"Retired": {"e001": "confirmed"}}}}
            registry.write_text(json.dumps(initial))
            # Dirty worktree data must not leak into the paired navigation.
            (repo / unit_path).write_text("{}")
            refresh_source("Qatlib", repo, pair_excluded, registry)
            self.assertEqual(json.loads(registry.read_text())["Qatlib"]["findings"], {})
            with patch("build_live_portal.SOURCE_INDEX", registry):
                digest, count = publish_module_routes(pair_excluded, unit_index, {module}, repo)
                raw = (repo / f"unit-modules-{digest[:16]}.json").read_bytes()
                self.assertEqual(hashlib.sha256(raw).hexdigest(), digest)
                self.assertEqual(count, 1)
                self.assertEqual(json.loads(raw), {"code": public, "metadata": rev_excluded, "units": {"Owner": [module]}})
                sources = publish_sources(pair_excluded, 1, repo)
                self.assertNotIn(module, (repo / Path(sources).name).read_text())
                sources = publish_sources(pair_excluded, 1, repo, {"Kept": {}}, {}, {"Retired":"source_unavailable"})
                core = json.loads((repo / Path(sources).name).read_text())["Qatlib"]
                self.assertEqual((core["count"], core["excluded"]), (1, ["Retired"]))
                for excluded in ({"Kept":"source_unavailable"}, {"Retired":"unknown"}, {"../P":"source_unavailable"}):
                    with self.assertRaisesRegex(ValueError, "paper exclusion"):
                        publish_sources(pair_excluded, 1, repo, {"Kept": {}}, {}, excluded)
                with self.assertRaisesRegex(ValueError, "Unknown Lean module"):
                    publish_module_routes(pair_excluded, unit_index, set(), repo)
                with self.assertRaisesRegex(ValueError, "hash mismatch"):
                    publish_module_routes(pair_excluded, unit_index, {module}, repo, repo / "metadata")
                self.assertEqual(publish_module_routes(dict(pair_excluded, metadata_commit="b"*40),
                                                       unit_index, {module}, repo), (None, None))
            git("restore", unit_path)

            # Dropping a paper without listing it in excluded_papers must still fail.
            save("metadata/manifest.json", {
                "schema_version": 4,
                "libraries": [{"namespace": "Qatlib", "commit": public,
                               "repository": "quantum-atlas-ai/qatlib", "lean_toolchain": "tc"}],
            })
            rev_unlisted = commit()
            pair_unlisted = dict(pair_excluded, metadata_commit=rev_unlisted)
            registry.write_text(json.dumps(initial))
            with self.assertRaisesRegex(ValueError, "missing errata.*Retired"):
                refresh_source("Qatlib", repo, pair_unlisted, registry)

    def test_navigation_is_scoped_to_immutable_sources(self):
        from build_live_portal import SOURCE_INDEX, ASSESSMENTS, publish_sources
        data = json.loads(SOURCE_INDEX.read_text())
        self.assertIn("Qatlib", data)
        for name, spec in data.items():
            self.assertRegex(name, r"^Qatlib[A-Za-z]*$")
            self.assertLessEqual(len(spec["findings"]), spec["count"])
            for entry in spec["findings"].values():
                self.assertLessEqual(set(entry.values()), ASSESSMENTS)
            if spec["count"]:
                self.assertEqual(set(spec["indexes"]), {"papers.json", "reader/catalog.json"})
                for digest in spec["indexes"].values():
                    self.assertRegex(digest, "^[a-f0-9]{64}$")
            if "run" in spec:
                self.assertRegex(spec["run"]["job"], "^[0-9]+/job/[0-9]+$")
                self.assertRegex(spec["run"]["head"], "^[a-f0-9]{40}$")
        pair = {"public_commit": "c"*40, "metadata_commit": "d"*40, "package": {"version": "1"},
                "lean_toolchain": "tc", "files": {"metadata/papers.json": "a"*64, "metadata/reader/catalog.json": "b"*64}}
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp)
            nav = publish_sources(pair, 12, path)
            published = json.loads((path/Path(nav).name).read_text())
            self.assertIsNone(published["Qatlib"]["findings"])
            self.assertEqual(published["Qatlib"]["count"], 12)
            self.assertEqual(published["Qatlib"]["revision"], "d"*40)
            for name in data.keys() - {"Qatlib"}:
                self.assertEqual(published[name], data[name])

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
        doc += ('<a href="../docs/references.html">API Bibliography</a>'
                '<a href="https://github.com/org/qatlib/blob/main/docs/getting-started.md#first-build">Guide</a>'
                '<a href="https://github.com/org/qatlib/blob/main/lean-toolchain">Compiler</a>'
                '<a href="modules.html#Qatlib/Concepts/Execution/Programs">Programs</a>')
        result=rewrite_docgen_links(doc,prefix="../",locale="en/",repository="org/qatlib",revision="a"*40,
                                    portal_revision="b"*40,metadata_repository="org/metadata",metadata_revision="c"*40)
        self.assertIn("https://github.com/org/qatlib/blob/"+"a"*40+"/Qatlib/Foo.lean",result)
        self.assertIn("https://github.com/org/metadata/blob/"+"c"*40+"/metadata/references.bib",result)
        self.assertIn("https://github.com/org/qatlib/blob/"+"b"*40+"/docs/getting-started.md#first-build",result)
        self.assertIn("https://github.com/org/qatlib/blob/"+"a"*40+"/lean-toolchain",result)
        self.assertIn('href="../en/units.html?q=Qatlib.Concepts.Execution.Programs"',result)
        self.assertNotIn("API Bibliography",result)
        self.assertIn('action="../en/papers.html"',result)
        self.assertIn('href="../en/units.html"',result)
        self.assertNotIn('docs/search.html',result)
        self.assertIn('href="../en/papers.html"',result)
        self.assertIn('href="../en/units.html?level=Concepts"',result)

    def test_pinned_raw_retry_bypasses_transient_errors_only(self):
        from io import BytesIO
        from unittest.mock import patch, call
        from urllib.error import HTTPError
        from build_live_portal import read_pinned_bytes
        url = "https://example.test/" + "c" * 40 + "/metadata/units.json"
        with patch("build_live_portal.time.sleep"), patch("build_live_portal.urlopen") as request:
            request.side_effect = [HTTPError(url, 503, "temporary", {}, None), BytesIO(b"paired")]
            self.assertEqual(read_pinned_bytes(url), b"paired")
            self.assertEqual(request.call_args_list, [call(url, timeout=30), call(url+"?attempt=2", timeout=30)])
            request.reset_mock()
            request.side_effect = HTTPError(url, 404, "missing", {}, None)
            with self.assertRaises(HTTPError):
                read_pinned_bytes(url)
            request.assert_called_once_with(url, timeout=30)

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

    def test_reader_skip_target_and_localized_fallback(self):
        from build_live_portal import reader_placeholder, site

        rev = "a" * 40
        attributes = {"data-live-reader": "paper", "data-reader-id": 'A"&B',
                      "data-metadata-repository": "example/metadata", "data-core-metadata": rev}
        for lang, status, label in (("en", "Loading pinned Metadata", "View Metadata"),
                                    ("zh", "正在读取本版元数据", "查看本版元数据")):
            with self.subTest(lang=lang):
                page = site.render_page_shell(
                    title="Example", lang=lang, page_slug="papers/P/index.html", root_prefix="../../",
                    toolchain_tag="v4.35.0", wordmark_nav="", body_html=reader_placeholder(lang, attributes))
                self.assertEqual(page.count('id="main-content"'), 1)
                self.assertIn('href="#main-content"', page)
                self.assertIn('<main id="main-content" tabindex="-1"', page)
                self.assertIn('data-reader-id="A&quot;&amp;B"', page)
                self.assertIn(f'<p role="status">{status}', page)
                self.assertIn(f'<a href="https://github.com/example/metadata/tree/{rev}/metadata">{label}</a>', page)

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

    def test_long_module_names_wrap_without_clipping_source_code(self):
        from build_live_portal import site
        from playwright.sync_api import sync_playwright

        module = "Qatlib.Foundations.Information.States.PureStateMath.AncillaRegister"
        text = f"import {module}"
        with sync_playwright() as pw:
            browser = pw.chromium.launch(executable_path=os.environ.get("CHROME_EXECUTABLE"))
            page = browser.new_page()
            for lang in ("zh-Hans", "en"):
                page.set_content(f"""<!doctype html><html lang="{lang}"><style>{site.SITE_CSS}</style>
                    <main><section class="section"><div class="areas-grid">
                      <div class="area-card"><div class="chip-list">
                        <a class="dir-chip">{module.replace(".", "/")}</a>
                      </div></div>
                    </div></section>
                    <div class="docs-shell"><aside></aside><article class="prose">
                      <ul><li><code>{module}</code></li></ul>
                      <table><tr><td>Lean</td><td><code>{module}</code></td></tr></table>
                      <div class="code-card"><pre><code>{text}</code></pre></div>
                    </article></div></main></html>""")
                for width in (320, 390, 768, 1200):
                    with self.subTest(lang=lang, width=width):
                        page.set_viewport_size({"width": width, "height": 720})
                        self.assertLessEqual(page.evaluate("document.documentElement.scrollWidth"), width + 1)
                        for selector in (".dir-chip", ".area-card", ".prose", ".prose li", ".prose td:last-child"):
                            extra = page.locator(selector).evaluate("e => e.scrollWidth - e.clientWidth")
                            self.assertLessEqual(extra, 1, selector)
                        self.assertEqual(page.locator("pre code").text_content(), text)
                        self.assertEqual(page.locator("pre").evaluate("e => getComputedStyle(e).overflowX"), "auto")
            browser.close()

    def test_aliases_retain_queries_and_anchors_without_changing_the_destination(self):
        from build_live_portal import excluded_paper_notice, redirect_page
        from playwright.sync_api import sync_playwright
        host = "https://example.test/qatlib/"
        fqn = "Qatlib.Papers.Retired.example"
        modules = {"Qatlib.Papers.Retired.Proof", "Qatlib.Papers.Other.OtherProof"}
        def serve(route):
            path = urlsplit(route.request.url).path
            if path.endswith("/zh/units.html"):
                content = redirect_page("../units.html")
            elif path.endswith("/modules.html"):
                content = redirect_page("units.html")
            elif path.endswith("/papers/Retired.html"):
                content = redirect_page("Retired/")
            elif path.endswith("/papers/Retired/"):
                lang = "en" if "/en/" in path else "zh"
                content = '<div class="lang-options"><a href="other">Switch</a></div>'
                content += excluded_paper_notice("Retired", lang, modules, "org/qatlib", "a"*40, "org/meta", "b"*40)
            else:
                content = "<p>Destination</p>"
            route.fulfill(content_type="text/html",body=content)

        with sync_playwright() as p:
            browser = p.chromium.launch(executable_path=os.environ.get("CHROME_EXECUTABLE"))
            page = browser.new_page()
            page.set_default_timeout(5000)
            page.route("**/*",serve)
            query = "?q=Leaf&url=https://other.test/#//other.test/"
            page.goto(host+"zh/units.html"+query)
            page.wait_for_url(host+"units.html"+query)
            for old,new in (("layer=Concepts","units.html?level=Concepts"),("layer=Papers","papers.html"),
                            ("Qatlib/Papers/Kept/Result","papers.html?q=Kept")):
                page.goto(host+"en/modules.html#"+old)
                page.wait_for_url(host+"en/"+new)
            for lang in ("","en/"):
                page.goto(host+lang+"papers/Retired.html#"+fqn)
                page.wait_for_url(host+lang+"papers/Retired/#"+fqn)
                lookup = page.locator("[data-lookup]")
                self.assertEqual(lookup.get_attribute("href"),host+lang+"units.html?fqn="+fqn)
                self.assertTrue(page.locator(".lang-options a").get_attribute("href").endswith("#"+fqn))
                self.assertEqual(page.locator("li a").get_attribute("href"),
                                 "https://github.com/org/qatlib/blob/"+"a"*40+"/Qatlib/Papers/Retired/Proof.lean")
                self.assertIn("/org/meta/blob/"+"b"*40+"/metadata/manifest.json",
                              page.locator(".prose-header a").get_attribute("href"))
                self.assertNotIn("OtherProof",page.content())
            browser.close()

    def test_historical_paper_routes_preserve_locale_and_translate_anchors(self):
        from build_live_portal import transferred_page
        from playwright.sync_api import sync_playwright
        row = {"repository":"QatlibExample","paper":"New",
               "anchors":{"e001":"e003","A.f":"B.f"},
               "providers":{"Third.f":["Qatlib","Provider","Third.f"]}}
        def serve(route):
            url = urlsplit(route.request.url)
            suffix = url.path.split("/papers/")[-1]
            if suffix in ("Old/", "Old.html"):
                return route.fulfill(content_type="text/html",body=transferred_page("Old",row,2 if suffix=="Old/" else 1))
            route.fulfill(body="<html>OK</html>",content_type="text/html")
        with sync_playwright() as p:
            browser = p.chromium.launch(executable_path=os.environ.get("CHROME_EXECUTABLE"))
            page = browser.new_page()
            page.route("https://example.test/**",serve)
            for language in ("", "en/"):
                base = "https://example.test/qatlib/"+language
                for old, new in (("e001","e003"),("A.f","B.f"),("c017","c017")):
                    page.goto(base+"papers/Old/#"+old)
                    page.wait_for_url(base+"paper.html?repo=QatlibExample&id=New#"+new,timeout=4000)
                page.goto(base+"papers/Old.html#Third.f")
                page.wait_for_url(base+"papers/Provider/#Third.f",timeout=4000)
            browser.close()

    def test_compiled_object_is_pinned_and_navigable(self):
        import gzip
        from playwright.sync_api import sync_playwright
        script = Path(__file__).parent / "site" / "object-browser.js"
        code, meta, rev = "a"*40, "b"*40, "c"*40
        name, square = "Qatlib.M.phaseS", "Qatlib.M.phaseS_square"
        owner = "unit/G"
        row = dict(fqn=name, kind="def", module="Qatlib.Real.Address", line=1, last=1,
                   fields=[], constructors=[], note="Phase <em>gate</em>", type="Matrix Bool Bool",
                   used_by={"type_refs":[square]}, proof_refs=None, value_refs=[], type_refs=[])
        data = json.dumps(dict(owner=owner, code=code, metadata=meta,
            declarations=[row, dict(row, fqn=square, kind="theorem", type_refs=[name], proof_refs=[])]))
        index = json.dumps(dict(format="qatlib.objects.v1", namespace="Qatlib", code=code, metadata=meta,
            owners={owner:dict(sha256=hashlib.sha256(data.encode()).hexdigest(), declarations=2, definitions=1)}))
        digest = hashlib.sha256(index.encode()).hexdigest()
        def route(req):
            url = req.request.url
            if url.startswith("https://example.test/"):
                return req.fulfill(content_type="text/html",body='<main></main><span id="count"></span><div id="holder"></div>')
            if "/qatlib/" in url:
                self.assertTrue(url.endswith(code+"/Qatlib/Real/Address.lean"))
                content = b"def phaseS := diagonal"
            else:
                self.assertIn(rev+"/object-index/",url)
                content = index.encode() if url.endswith("index.json") else gzip.compress(data.encode())
            req.fulfill(body=content,headers={"Access-Control-Allow-Origin":"*"})
        with sync_playwright() as p:
            browser=p.chromium.launch(executable_path=os.environ.get("CHROME_EXECUTABLE"))
            page=browser.new_page()
            page.route("**/*",route)
            page.set_default_timeout(5000)
            for pin,checksum,ok in [(code,digest,True),(code,"f"*64,False),("e"*40,digest,False)]:
                page.goto("https://example.test/")
                page.add_script_tag(path=script)
                page.evaluate("""([code,meta,rev,digest])=>{
                  const root=document.querySelector('main');
                  Object.assign(root.dataset,{publicCommit:code,coreMetadata:meta,objectCommit:rev,objectDigest:digest});
                  const node=(tag,text,cls)=>{const e=document.createElement(tag);
                    e.className=cls||'';e.textContent=text||'';return e;};
                  const api=window.qatlibObjects(root,{node,link:t=>node('a',t),source:x=>x,
                    unitRoute:()=>'',copyButton:(t,x)=>node('button',x),t:x=>x,units:{G:{level:'Concepts'}}});
                  api.mount('unit/G',document.getElementById('holder'),document.getElementById('count'));
                }""",[pin,meta,rev,checksum])
                if not ok:
                    page.get_by_text("Retry",exact=True).wait_for()
                    self.assertFalse(page.locator(".qo-card").count())
                    continue
                page.locator(".qo-card > summary").click()
                self.assertEqual(page.locator("#count").inner_text(),"1")
                self.assertFalse(page.locator("em").count())
                self.assertIn("import Qatlib.Real.Address",page.locator("#holder").inner_text())
                page.get_by_text("Show definition",exact=True).click()
                page.locator(".qo-source").wait_for()
                self.assertIn("def phaseS",page.locator(".qo-source").inner_text())
                page.locator(".qo-links summary").click()
                page.get_by_text("phaseS_square", exact=True).wait_for()
            browser.close()

    def test_independent_paper_libraries(self):
        from playwright.sync_api import sync_playwright
        assets = Path(__file__).parent / "site"
        grades = dict(math="B", asymptotic="D", circuit="C", resource="not_applicable")
        data = {
            "papers.json": {"P": dict(title="Test <b>paper</b>", year="2026", claims=1, theorems=0,
                                     modules=["Qatlib.Papers.P.Result"])},
            "reader/catalog.json": {"schema_version": 4, "papers": [{"id": "P", "grades": grades}]},
        }
        digest = {k: hashlib.sha256(json.dumps(v).encode()).hexdigest() for k,v in data.items()}
        core = dict(en="Core", zh="主库", revision="m", code="c", qatlib="c", reference="m", count=1,
                    version="v1", lean="tc", indexes=digest, findings={"P":{"e001":"no_defect"}})
        domain = dict(core, en="Domain", revision="r", code="l", findings={"P":{"e001":"confirmed"}})
        core["groups"] = {"zoo":["P"],"domain":[],"review":[]}
        core["excluded"] = ["Retired"]
        domain["tag"] = "v2026.12.1"
        registry = dict(Qatlib=core, QatlibExample=domain, QatlibEmpty=dict(domain, count=0, findings={}),
                        QatlibBroken=dict(domain, indexes={"papers.json":"x", "reader/catalog.json":"x"}))
        data.update({
            "manifest.json": {"schema_version":4, "libraries":[
                dict(namespace="QatlibExample",commit="l",lean_toolchain="tc")]},
            "units.json": {},
            "papers/P.json": dict(id="P", title="Test", authors=[], year="2026", source={},
                claims=[], supplemental_results=[], theorem_bindings=[],
                coverage_claims={key:dict(rank=value) for key,value in grades.items()},
                errata=[dict(id="e001", classification="typo", claims=[], summary="Text",
                             assessment=dict(status="confirmed",basis="Reason"),
                             source=dict(locator="p. 12",evidence_urls=["https://example.test/"]))]),
            "reader/papers/P.json": {"id":"P","theorems":[]}
        })
        language = "en"
        requests = []
        def serve(route):
            url = urlsplit(route.request.url)
            if url.path in ("/papers.html","/paper.html"):
                kind = "papers" if url.path == "/papers.html" else "domain-paper"
                return route.fulfill(content_type="text/html", body=(
                    f'<html lang="{language}"><main data-live-reader="{kind}" data-locale-root="./" '
                    'data-paper-sources="/nav.json" data-metadata-base="https://example.test/metadata/" '
                    'data-core-metadata="m" data-public-commit="c"></main></html>'))
            if url.path == "/nav.json":
                return route.fulfill(json=registry)
            requests.append(url.path)
            return route.fulfill(body=json.dumps(data[url.path.split("/metadata/")[-1]]),
                                 headers={"Access-Control-Allow-Origin":"*"})
        with sync_playwright() as p:
            browser = p.chromium.launch(executable_path=os.environ.get("CHROME_EXECUTABLE"))
            page = browser.new_page()
            page.route("**/*",serve)
            def open_route(path):
                requests.clear()
                page.goto("https://example.test/"+path)
                for file in ("paper-library.js","metadata-live-reader.js"):
                    page.add_script_tag(path=assets/file)
                page.locator("[data-reader-ready]").wait_for(timeout=5000)
            open_route("papers.html")
            self.assertEqual(page.locator("[data-reader-item=P]").count(),2)
            self.assertEqual(page.locator(".pl-alert p").count(),1)
            self.assertFalse(page.locator(".pl-row h3 b").count())
            self.assertEqual(len(requests),6)
            badge = page.locator(".pl-row .pl-confirmed")
            self.assertEqual(badge.all_text_contents(), ["Confirmed 1"])
            language = "zh-CN"
            page.set_viewport_size({"width": 390, "height": 844})
            open_route("papers.html?repo=QatlibExample")
            self.assertEqual(badge.all_text_contents(), ["已确认 1 论文勘误"])
            domain["findings"]["P"].update(e002="confirmed", e003="documented", e004="no_defect")
            open_route("papers.html?repo=QatlibExample&tab=errata")
            self.assertEqual(badge.all_text_contents(), ["已确认 2 论文勘误"])
            self.assertIn("已确认 2 论文勘误", page.locator(".pl-status").inner_text())
            self.assertEqual(page.locator(".pl-row .pl-documented").inner_text(), "仅记录 1")
            self.assertEqual(page.locator(".pl-row .pl-no_defect").inner_text(), "核查无误 1")
            self.assertEqual(page.locator('option[value="confirmed"]').inner_text(), "已确认")
            domain["findings"]["P"] = {"e001":"confirmed"}
            open_route("papers.html?repo=Qatlib")
            self.assertFalse(badge.count())
            page.set_viewport_size({"width": 1280, "height": 900})
            language = "en"
            open_route("papers.html?repo=Qatlib&group=zoo")
            self.assertEqual(page.locator("[data-reader-item=P]").count(), 1)
            self.assertIn("group=zoo", page.locator(".pl-tabs a[href*='errata']").get_attribute("href"))
            open_route("papers.html?repo=Qatlib&group=review")
            self.assertEqual(page.locator("[data-reader-item]").count(), 0)
            open_route("papers.html?repo=Qatlib&q=retired")
            self.assertEqual(page.locator("[data-reader-item]").count(), 0)
            self.assertTrue(page.locator(".pl-list a").get_attribute("href").endswith("/papers/Retired/"))
            self.assertIn("0 records",page.locator(".pl-status").inner_text())
            open_route("papers.html?repo=QatlibExample")
            self.assertEqual(len(requests), 2)
            self.assertIn("/QatlibExample/tree/v2026.12.1", page.locator(".qt-snapshot .qt-tag").get_attribute("href"))
            paper = page.locator("[data-paper-node=P]")
            paper.locator("summary").click()
            self.assertTrue(paper.locator("a[href*='#e001']").is_visible())
            self.assertIn("repo=QatlibExample", paper.locator("a[href*='#theorems']").get_attribute("href"))
            self.assertEqual(len(requests), 2)
            open_route("papers.html?tab=errata&status=confirmed")
            href=page.locator("[data-reader-item]").get_attribute("href")
            self.assertTrue(href.endswith("paper.html?repo=QatlibExample&id=P#errata"))
            open_route(href.split("test/")[1])
            self.assertTrue(all("/QatlibExample/r/" in path for path in requests))
            self.assertIn("/QatlibExample/blob/r/metadata/papers/P.json",
                          page.locator("#errata+div a").first.get_attribute("href"))
            self.assertIn("/qatlib/blob/c/",page.locator(".pl-commands a").last.get_attribute("href"))
            self.assertIn("lake build +Qatlib.Papers.P.Result",page.locator(".pl-commands pre").inner_text())
            core["transfers"] = {"Old": {"repository":"QatlibExample", "paper":"P", "anchors":{"e002":"e001"}}}
            core["transfers"]["Old"]["retained"] = ["Qatlib.Papers.Old.Compatibility"]
            core["groups"]["domain"] = []
            data["papers/P.json"]["relations"] = [
                dict(kind="cites", target="external:quantum-atlas-ai/Qatlib/P"),
                dict(kind="cites", target="Old:e002"),
            ]
            open_route("papers.html?repo=Qatlib&group=domain&q=Old")
            self.assertEqual(page.locator("[data-reader-item]").count(),1)
            open_route("paper.html?repo=QatlibExample&id=P")
            refs=page.locator("#relations+ul a").evaluate_all("xs=>xs.map(x=>x.href)")
            self.assertTrue(refs[0].endswith("papers/P/"))
            self.assertTrue(refs[1].endswith("paper.html?repo=QatlibExample&id=P#e001"))
            module = "QatlibExample.Papers.P.Result"
            data["papers.json"]["P"]["modules"] = ["Qatlib.Papers.P.Shared",module]
            data["reader/papers/P.json"]["theorems"] = [dict(fqn="P.f", module=module, statement="Example")]
            page.goto("about:blank")
            open_route("paper.html?repo=QatlibExample&id=P#module-Qatlib.Papers.Old.Result")
            self.assertEqual(page.locator(".pl-commands select").input_value(), module)
            self.assertTrue(page.url.endswith("#module-"+module))
            page.goto("about:blank")
            open_route("paper.html?repo=QatlibExample&id=P#module-Qatlib.Papers.P.Shared")
            self.assertEqual(page.locator(".pl-commands select").input_value(),"Qatlib.Papers.P.Shared")
            page.goto("about:blank")
            open_route("paper.html?repo=QatlibExample&id=P#module-Qatlib.Papers.Old.Compatibility")
            self.assertEqual(page.locator(".pl-commands select").input_value(),"Qatlib.Papers.Old.Compatibility")
            self.assertIn("Qatlib.Papers.Old.Compatibility", page.locator(".pl-commands pre").inner_text())
            self.assertTrue(page.url.endswith("#build"))
            open_route("papers.html?tab=build")
            self.assertFalse(requests)
            open_route("papers.html?repo=QatlibEmpty")
            self.assertFalse(requests)
            browser.close()


    def test_topic_filter_and_exact_fqn_read_only_the_matching_shard(self):
        from playwright.sync_api import sync_playwright
        assets = Path(__file__).parent / "site"
        unit = {"level":"Foundations", "topic":"Information.Channels", "domains":[], "title":"Channels"}
        other = dict(unit, level="Concepts")
        fqn = "Qatlib.Channel.sample"
        prefix = hashlib.sha256(fqn.encode()).hexdigest()[0]
        path = "theorems/"+prefix+".json"
        shard = {fqn: {"unit_id":"Channel", "module":"Qatlib.Concepts.Information.Channels.Channel.Example",
                       "file":"Qatlib/Concepts/Information/Channels/Channel/Example.lean", "statement":"example"}}
        digest = lambda obj: hashlib.sha256(json.dumps(obj).encode()).hexdigest()
        index = {"format":"qatlib-theorem-shards-v1", "schema_version":4, "count":1,
                 "shards":[dict(file=path, prefix=prefix, count=1, sha256=digest(shard))]}
        data = {"manifest.json": {"schema_version":4, "libraries":[dict(namespace="Qatlib",commit="c")]},
                "units.json": {"Channel":unit, "Other":other}, "domains.json": {},
                "theorems.json":index, path:shard}
        requests = []
        def serve(route):
            name = urlsplit(route.request.url).path[1:]
            if name == "units.html":
                return route.fulfill(content_type="text/html",body=(
                    '<html lang="en"><main data-live-reader="units" data-locale-root="./" '
                    f'data-theorem-digest="{digest(index)}" data-metadata-base="./" '
                    'data-source-base="https://example.test/source/" data-public-commit="c"></main></html>'))
            requests.append(name)
            route.fulfill(body=json.dumps(data[name]))
        with sync_playwright() as p:
            browser = p.chromium.launch(executable_path=os.environ.get("CHROME_EXECUTABLE"))
            page = browser.new_page()
            page.route("https://example.test/**",serve)
            page.goto("https://example.test/units.html?level=Foundations&topic=Information.Channels")
            page.add_script_tag(path=assets/"metadata-live-reader.js")
            page.locator("[data-reader-ready]").wait_for(timeout=5000)
            self.assertEqual(page.locator("[data-reader-item]").get_attribute("data-reader-item"),"Channel")
            self.assertCountEqual(requests, ["manifest.json", "units.json", "domains.json"])
            page.locator(".qt-lookup summary").click()
            page.locator(".qt-lookup input").fill("#check "+fqn)
            page.locator(".qt-lookup form button").click()
            page.locator("[data-theorem-fqn]").wait_for(timeout=5000)
            self.assertEqual(requests[-2:], ["theorems.json", path])
            self.assertTrue(page.locator(".qt-lookup .mr-links a").get_attribute("href").endswith(
                "units/Foundations/Channel/#"+fqn))
            self.assertEqual(page.locator(".qt-lookup code").inner_text(), "example")
            page.locator("[data-reader-filter=level]").select_option("Concepts")
            self.assertEqual(page.locator("[data-reader-item]").get_attribute("data-reader-item"),"Other")
            self.assertNotIn("topic=",page.url)
            self.assertIn("fqn="+fqn,page.url)
            requests.clear()
            page.reload()
            page.add_script_tag(path=assets/"metadata-live-reader.js")
            page.locator("[data-theorem-fqn]").wait_for(timeout=5000)
            self.assertCountEqual(requests, ["manifest.json", "units.json", "domains.json", "theorems.json", path])
            browser.close()

    def test_module_routes_use_real_owners_and_keep_exact_release_on_retry(self):
        from playwright.sync_api import sync_playwright
        reader = Path(__file__).parent / "site" / "metadata-live-reader.js"
        unit = dict(level="Concepts", topic="Execution.Programs", domains=["logic"], title="Real owner")
        module = "Qatlib.Concepts.Other.Directory.ProgramKit"
        file = module.replace(".", "/") + ".lean"
        index = dict(code="c", metadata="m", units={"Owner":[module], "Empty":[]})
        data = {
            "manifest.json": {"schema_version":4, "libraries":[dict(namespace="Qatlib",commit="c")]},
            "units.json": {"Owner":unit, "Empty":dict(unit,level="Foundations",title="Empty",domains=[])},
            "papers.json": {}, "domains.json": {"domains":[dict(id="logic", title="Logic")]},
            "units/Concepts/Owner.json": dict(unit,id="Owner",relations=[],modules=[dict(module=module,file=file)]),
            "reader/units/Owner.json": dict(id="Owner",theorems=[]),
        }
        requests = []
        mode = "ok"
        def serve(route):
            url = urlsplit(route.request.url)
            if url.path in ("/units.html", "/units/Concepts/Owner/"):
                kind = "units" if url.path == "/units.html" else "unit"
                raw = json.dumps(dict(index,metadata="old") if mode=="stale" else index).encode()
                digest = hashlib.sha256(raw).hexdigest() if mode!="damaged" else "0"*64
                return route.fulfill(content_type="text/html",body=(
                    f'<html lang="en"><main data-live-reader="{kind}" data-reader-id="Owner" data-locale-root="/" '
                    f'data-module-routes="/modules.json" data-module-digest="{digest}" data-metadata-base="/m/metadata/" '
                    'data-core-metadata="m" data-metadata-repository="org/data" '
                    'data-source-base="https://example.test/source/c/" data-public-commit="c"></main></html>'))
            requests.append((url.path, url.query))
            if url.path == "/modules.json":
                return route.fulfill(body=json.dumps(dict(index,metadata="old") if mode=="stale" else index))
            self.assertTrue(url.path.startswith("/m/metadata/"))
            name = url.path.removeprefix("/m/metadata/")
            if mode=="missing" and name=="manifest.json":
                return route.fulfill(status=404)
            if name=="domains.json" and (mode=="labels" or url.query!="attempt=3"):
                return route.fulfill(status=503)
            route.fulfill(body=json.dumps(data[name]))

        with sync_playwright() as p:
            browser = p.chromium.launch(executable_path=os.environ.get("CHROME_EXECUTABLE"))
            page = browser.new_page()
            page.set_default_timeout(6000)
            page.route("https://example.test/**",serve)
            def visit(suffix=""):
                requests.clear()
                page.goto("https://example.test/units.html"+suffix)
                page.add_script_tag(path=reader)
            visit()
            page.locator("[data-reader-ready]").wait_for()
            self.assertIn("Definition lookup is unavailable",page.locator("main").inner_text())
            self.assertNotIn(("/modules.json",""),requests)
            page.wait_for_function("document.querySelector('[data-reader-filter=domain]').options[1].text==='Logic'")
            self.assertEqual([q for path,q in requests if path.endswith('/domains.json')],["","attempt=2","attempt=3"])
            search = page.locator("[data-reader-filter=search]")
            for term in ("ProgramKit", "public import "+module, "./"+file, file.replace("/", "\\")):
                search.fill(term)
                page.locator(".qt-import").wait_for()
                self.assertEqual(page.locator("[data-reader-item]").get_attribute("data-reader-item"),"Owner")
                self.assertEqual(page.locator(".qt-import").inner_text(),module)
            self.assertEqual(requests.count(("/modules.json","")),1)
            self.assertFalse(any("/units/" in path for path,_ in requests))
            search.fill("Qatlib.Concepts.Execution.Programs.Owner")
            self.assertFalse(page.locator("[data-reader-item]").count())
            search.fill("import "+module)
            page.locator(".qt-import").click()
            self.assertTrue(page.url.endswith("/units/Concepts/Owner/#import-"+module))
            page.add_script_tag(path=reader)
            card = page.locator(f'article[id="import-{module}"]')
            self.assertEqual(card.locator('h3').inner_text(), module)
            self.assertTrue(card.locator('a').get_attribute("href").endswith("/source/c/"+file))

            for mode, message in (("damaged","Index digest mismatch"),("stale","Module index version mismatch")):
                visit("?q=Owner")
                page.get_by_text(message,exact=False).first.wait_for()
                self.assertEqual(page.locator("[data-reader-item]").count(),1)
                self.assertEqual(requests.count(("/modules.json","")),1)
                self.assertFalse(page.locator(".qt-import").count())
            mode = "labels"
            visit("?q=ProgramKit&domain=logic")
            page.locator(".qt-import").wait_for()
            page.get_by_text("Domain labels unavailable.",exact=False).wait_for()
            self.assertEqual(page.locator("[data-reader-filter=domain]").input_value(),"logic")
            mode = "missing"
            visit()
            recovery = page.get_by_text("Open pinned Metadata")
            self.assertEqual(recovery.get_attribute("href"),"https://github.com/org/data/tree/m/metadata")
            self.assertEqual([q for path,q in requests if path.endswith('/manifest.json')],[""])
            browser.close()

    def test_bilingual_catalog_filters_and_evidence(self):
        from playwright.sync_api import sync_playwright

        script = Path(__file__).parent / "site/metadata-live-reader.js"
        grades = {"circuit": "D", "resource": "not_applicable", "asymptotic": "C-", "math": "B+"}
        paper = {
            "id": "P", "title": "Example", "authors": [], "year": "2026",
            "source": {"url": "https://example.test/source.pdf"},
            "claims": [
                {"id": "c001", "statement": "x \x0f y"},
                {"id": "c002", "statement": r"Let $x^2$ and $$\frac{1}{3}$$ with \$1 and $\unknownMacro$."},
                {"id": "c003", "statement": r"$\href{https://invalid.test}{bad}$ and $\gdef\leak{z}x$ and $\leak$."},
            ],
            "supplemental_results": [{"id": "s001", "statement": "Restricted input",
                                      "basis": {"locator": "Figure 2", "note": "At the endpoint"}}],
            "errata": [
                {"id": key, "classification": "counterexample", "claims": ["c001"],
                 "source": {"locator": "Eq. (2)", "evidence_urls": []}, "summary": "Witness",
                 "assessment": {"status": status, "basis": "Direct calculation"}}
                for key, status in [("e001", "confirmed"), ("e002", "documented"), ("e003", "no_defect")]
            ],
            "theorem_bindings": [
                {"fqn": "P.first", "claims": ["c001", "c002"], "note": "For n < 2 <i>only</i>"},
                {"fqn": "P.second", "claims": [], "supplemental": "s001"},
            ],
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
            "papers.json": {"P": dict(title="Example", year="2026", claims=3, theorems=2, supplemental_results=1)},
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
                    page.set_content(f'<!doctype html><html lang="{lang}"><base href="https://example.test/">'
                                     f'<main class="metadata-reader" data-live-reader="{kind}" data-reader-id="P" data-locale-root="./" '
                                     'data-metadata-base="./" data-public-commit="rev"></main></html>')
                    if kind == "paper":
                        page.add_style_tag(content="html { scroll-behavior: smooth; }")
                        page.add_style_tag(path=script.parent / "metadata-reader.css")
                        self.assertEqual(page.evaluate("getComputedStyle(document.documentElement).scrollBehavior"),
                                         "auto")
                        page.add_script_tag(path=script.parent / "vendor/katex-0.19.2.min.js")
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
                claim = page.locator("#c001")
                self.assertEqual(claim.locator(".mr-result-text").inner_text(), "x � y")
                self.assertEqual(claim.locator(".mr-transcription a").get_attribute("href"),
                                 "https://example.test/source.pdf")
                self.assertEqual(claim.locator(".mr-finding-link.err").count(), 1)
                self.assertEqual(claim.locator(".mr-finding-link.supp").count(), 1)
                evidence = claim.locator(".mr-finding-link")
                self.assertEqual([urlsplit(a.get_attribute("href")).fragment for a in evidence.all()],
                                 ["e001", "e002", "e003"])
                self.assertEqual(evidence.last.inner_text(), "e003 · " + ("No defect" if lang == "en" else "核查无误"))
                self.assertEqual(page.locator("#c002 :is(.mr-transcription,.mr-finding-link)").count(), 0)
                self.assertEqual(page.locator(".mr-binding-note").all_text_contents(), ["For n < 2 <i>only</i>"] * 2)
                self.assertEqual(page.locator(".mr-binding-note i").count(), 0)
                self.assertEqual(page.locator("#s001 .mr-fqn-link").inner_text(), "P.second")
                self.assertIn("Figure 2", page.locator("#s001").inner_text())
                self.assertIn("At the endpoint", page.locator("#s001").inner_text())
                self.assertNotIn('"locator"', page.locator("#s001").inner_text())
                math = page.locator("#c002 .mr-result-text")
                self.assertEqual(math.locator("math").count(), 2)
                self.assertEqual(math.locator("msup").count(), 1)
                self.assertEqual(math.locator(".mr-display mfrac").count(), 1)
                self.assertIn(r"$\unknownMacro$", math.inner_text())
                self.assertEqual(page.locator("#c003 a").count(), 0)
                self.assertIn(r"$\href", page.locator("#c003").inner_text())
                self.assertIn(r"$\leak$", page.locator("#c003").inner_text())
                toggle = page.locator(".mr-tex-toggle")
                toggle.click()
                self.assertEqual(math.text_content(), paper["claims"][1]["statement"])
                self.assertEqual(page.locator("#c003 .mr-result-text").text_content(), paper["claims"][2]["statement"])
                toggle.click()
                self.assertEqual(math.locator("math").count(), 2)

                # Long jumps must keep the selected tab in view without moving
                # the whole document back to the navigation strip.
                page.set_viewport_size({"width": 320, "height": 480})
                page.add_style_tag(content="html { scroll-padding-top: 88px; }")
                # The ResizeObserver publishes the mobile tab height after
                # layout. Jump only once the old desktop height is gone.
                page.wait_for_function("""() => {
                    const side = document.querySelector('.mr-section-sidebar');
                    const reader = document.querySelector('[data-live-reader]');
                    return reader.style.getPropertyValue('--mr-tab-height') === side.offsetHeight + 'px';
                }""", timeout=5000)
                for anchor in ("errata", "claims"):
                    page.evaluate("key => document.getElementById(key).scrollIntoView()", anchor)
                    page.wait_for_function("""key => {
                        const tab = document.querySelector('.mr-section-tab[aria-current="location"]');
                        if (tab?.dataset.sectionTarget !== key) return false;
                        const box = tab.parentElement.getBoundingClientRect();
                        const r = tab.getBoundingClientRect();
                        const top = document.getElementById(key).getBoundingClientRect().top;
                        return r.left >= box.left - 1 && r.right <= box.right + 1
                            && top >= box.bottom - 1 && top < innerHeight;
                    }""", arg=anchor, timeout=5000)
                page.close()
            browser.close()


if __name__=="__main__":unittest.main()
