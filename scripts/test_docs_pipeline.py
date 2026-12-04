#!/usr/bin/env python3
# Copyright (c) 2026 Qatlib Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Regression tests for R2 publication, SQLite snapshots and portal validation."""

from __future__ import annotations

import ast
from contextlib import contextmanager
import io
import json
import os
from pathlib import Path
import shutil
import sqlite3
import subprocess
import sys
import tarfile
import tempfile
import textwrap
import unittest
from unittest.mock import patch

import docs_stage
import docs_checkpoint
import build_site
import docs_cache as cache

SOURCE = Path(__file__).resolve().parents[1]


@contextmanager
def fixture():
    previous = Path.cwd()
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        os.chdir(root)
        try:
            for name in cache.INPUTS:
                if name == "Qatlib":
                    continue
                path = Path(name)
                path.parent.mkdir(parents=True, exist_ok=True)
                if name in ("lake-manifest.json", "docbuild/lake-manifest.json"):
                    path.write_text('{"packages": []}\n')
                else:
                    path.write_text("fixture\n")
            Path("Qatlib").mkdir()
            Path("Qatlib/Example.lean").write_text("def example := 1\n")
            Path("lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
            subprocess.run(["git", "init", "-q"], check=True)
            subprocess.run(["git", "add", "."], check=True)
            yield root
        finally:
            os.chdir(previous)


def api_files(root: Path, doc: Path) -> None:
    names = ["index.html", "navbar.html", "style.css", "search.html", "search.js",
             "declaration-data.js", "references.html", "Qatlib.html",
             "declarations/declaration-data.bmp", build_site.DEPENDENCY_GRAPH_ASSET]
    names.extend(str(p.relative_to(root).with_suffix(".html")) for p in (root / "Qatlib").rglob("*.lean"))
    for name in names:
        path = doc / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("raw API\n")


@contextmanager
def snapshot_store():
    objects = {}

    def download(key, path):
        key = key.split("?", 1)[0]
        if key not in objects:
            return False
        path.write_bytes(objects[key])
        return True

    with patch.object(cache, "put", side_effect=lambda key, path: objects.update({key: path.read_bytes()})), \
            patch.object(cache, "get", side_effect=download):
        yield objects


def analysis_files() -> None:
    cache.BUILD.mkdir(parents=True, exist_ok=True)
    data = cache.BUILD / "doc-data"
    data.mkdir()
    (data / "Qatlib.Example.doc").write_text("analysis marker")
    with cache.database(cache.BUILD / "api-docs.db") as connection:
        connection.execute("CREATE TABLE modules(name TEXT PRIMARY KEY, source_url TEXT)")
        connection.execute("INSERT INTO modules VALUES ('Qatlib.Example', 'old-url')")


class DocsPipelineTests(unittest.TestCase):
    def test_checkpoint_survives_checkout_cleanup_and_rejects_mixed_pairs(self):
        with fixture() as root:
            analysis_files()
            key = cache.identity()[1]
            stamp = cache.BUILD / "analysis-input.sha256"
            stamp.write_text(key)
            location = root / "runner-cache" / "last"
            docs_checkpoint.transfer(cache.BUILD, location, key, restoring=False)
            saved = location / "api-docs.db"
            original = saved.read_bytes()
            marker = cache.BUILD / "doc-data/Missing.doc"
            marker.touch()
            docs_checkpoint.transfer(cache.BUILD, location, key, restoring=False)
            self.assertEqual(saved.read_bytes(), original)
            self.assertFalse((location / "doc-data/Missing.doc").exists())
            shutil.rmtree(cache.BUILD)
            docs_checkpoint.transfer(location, cache.BUILD, "different", restoring=True)
            self.assertFalse(cache.BUILD.exists())
            cache.BUILD.mkdir(parents=True)
            (cache.BUILD / "unrelated").touch()
            docs_checkpoint.transfer(location, cache.BUILD, key, restoring=True)
            self.assertEqual(stamp.read_text(), key)
            self.assertTrue((cache.BUILD / "unrelated").is_file())
            self.assertTrue((cache.BUILD / "doc-data/Qatlib.Example.doc").is_file())
            with patch.object(cache, "restore", side_effect=AssertionError("unexpected fetch")):
                cache.prepare_analysis(cold=False)

    def test_clean_html_batches_recycling_and_preserves_analysis(self):
        with fixture() as root:
            doc = cache.BUILD / "doc"
            doc.mkdir(parents=True)
            (doc / "index.html").write_text("old HTML")
            data = cache.BUILD / "doc-data"
            data.mkdir()
            keep = [data / "Qatlib.Example.doc", data / "Qatlib.Example.doc.trace",
                    data / "references.json"]
            for path in keep:
                path.write_text("analysis")
            targets = [doc, *(data / f"module-{i}.docs_built" for i in range(257)),
                       data / "docsHeader_built.trace", data / "declaration-data-old.bmp",
                       data / "backrefs-old.json"]
            for path in targets[1:]:
                path.write_text("old rendering marker")
            retired = root / "retired"
            retired.mkdir()

            def recycle(command, *, check):
                self.assertEqual(command[:2], ["trash-put", "--"])
                self.assertTrue(check)
                self.assertLessEqual(len(command) - 2, 128)
                for name in command[2:]:
                    path = Path(name)
                    shutil.move(str(path), retired / path.name)

            with patch.object(cache.subprocess, "run", side_effect=recycle) as run:
                cache.clean_html()
            self.assertEqual(run.call_count, 3)
            selected = [Path(name) for call in run.call_args_list for name in call.args[0][2:]]
            self.assertCountEqual(selected, targets)
            self.assertTrue(all(not path.exists() for path in targets))
            self.assertTrue(all(path.read_text() == "analysis" for path in keep))

    def test_clean_html_stops_on_failed_recycling_batch(self):
        with fixture():
            data = cache.BUILD / "doc-data"
            data.mkdir(parents=True)
            for i in range(129):
                (data / f"module-{i}.docs_built").write_text("marker")
            with patch.object(cache.subprocess, "run",
                              side_effect=subprocess.CalledProcessError(1, "trash-put")) as run:
                with self.assertRaises(subprocess.CalledProcessError):
                    cache.clean_html()
            self.assertEqual(run.call_count, 1)
            self.assertTrue(run.call_args.kwargs["check"])

    def test_cached_bib_prepass_is_rematerialized_after_html_cleanup(self):
        with fixture() as root:
            source = Path("docs/references.bib")
            source.write_text("@article{cached, title={Current bibliography}}\n")
            doc = cache.BUILD / "doc"
            doc.mkdir(parents=True)
            (doc / "references.bib").write_text("obsolete bibliography")
            data = cache.BUILD / "doc-data"
            data.mkdir()
            cached = data / "references.json"
            cached.write_text("cached bibPrepass result")

            def recycle(command, *, check):
                self.assertEqual(command[:2], ["trash-put", "--"])
                for name in command[2:]:
                    path = Path(name)
                    shutil.move(str(path), root / ("retired-" + path.name))

            with patch.object(cache.subprocess, "run", side_effect=recycle):
                cache.clean_html()
            self.assertFalse(doc.exists())
            script = (SOURCE / "scripts/build_docs.sh").read_text()
            rendering = script.split("python3 scripts/docs_cache.py clean-html\n", 1)[1]
            rendering = rendering.split("step dependency-graph python3 scripts/build_dependency_graph.py", 1)[0]
            # Simulate cached bibPrepass: fromDb checks its inputs without recreating the Bib file.
            phase = '''phase() {
                test "$1" = fromDb
                test "$2" = 4
                test "$3" = @Qatlib/Qatlib:docs
                test -f docbuild/.lake/build/doc-data/references.json
                cmp docs/references.bib docbuild/.lake/build/doc/references.bib
            }
            '''
            subprocess.run(["bash", "-euc", phase + rendering], check=True,
                           env={**os.environ, "LEAN_NUM_THREADS": "4"})
            self.assertEqual((doc / "references.bib").read_bytes(), source.read_bytes())
            self.assertEqual(cached.read_text(), "cached bibPrepass result")

    def test_portal_inputs_reuse_html_but_bibliography_and_lean_invalidate_it(self):
        with fixture():
            original = cache.identity()
            for name in ("README.md", "scripts/build_site.py", "docs/architecture.md",
                         "scripts/site/dependency-graph.js", "scripts/site/i18n.js",
                         "scripts/site/locales/zh-Hans.json", "scripts/site/locales/en.json"):
                path = Path(name)
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("portal change")
                subprocess.run(["git", "add", name], check=True)
            self.assertEqual(cache.identity(), original)
            for setting, value in (("DEPENDENCY_GRAPH_ASSET", "renamed.json.gz"),
                                   ("PANEL_LAYERS", cache.PANEL_LAYERS[::-1])):
                with self.subTest(setting=setting), patch.object(cache, setting, value):
                    graph_changed = cache.identity()
                    self.assertNotEqual(graph_changed[1], original[1])
                    self.assertEqual(graph_changed[2], original[2])
            Path("docs/references.bib").write_text("new bibliography")
            subprocess.run(["git", "add", "docs/references.bib"], check=True)
            changed = cache.identity()
            self.assertNotEqual(changed[1], original[1])
            self.assertEqual(changed[2], original[2])
            Path("Qatlib/Example.lean").write_text("def example := 2\n")
            subprocess.run(["git", "add", "Qatlib/Example.lean"], check=True)
            self.assertNotEqual(cache.identity()[1], changed[1])
            Path("docbuild/lake-manifest.json").write_text('{"packages": [1]}')
            self.assertNotEqual(cache.identity()[2], original[2])

    def test_two_registry_only_updates_reuse_the_same_api_input(self):
        import hashlib
        from paper_index import public_registry

        with fixture() as root:
            raw_id = cache.identity()
            directory = root / "metadata"
            directory.mkdir(exist_ok=True)
            catalog = directory / "papers.json"
            receipt = directory / "source.json"
            inputs = []
            for i in (1, 2):
                catalog.write_text(json.dumps({"Example": {"title": f"Public title {i}"}}))
                sha = hashlib.sha256(catalog.read_bytes()).hexdigest()
                receipt.write_text(json.dumps({"revision": f"{i:040x}", "sha256": sha}))
                subprocess.run(["git", "add", "metadata"], check=True)
                self.assertEqual(cache.identity(), raw_id)
                rows, info = public_registry(root)
                self.assertEqual(rows["Example"]["title"], f"Public title {i}")
                self.assertEqual(info["revision"], f"{i:040x}")
                inputs.append(info["sha256"])
            self.assertNotEqual(*inputs)
            catalog.write_text("{}")
            with self.assertRaisesRegex(ValueError, "does not match"):
                public_registry(root)

    def test_html_round_trip_and_corruption_leave_existing_output_untouched(self):
        with fixture() as root:
            doc = cache.BUILD / "doc"
            api_files(root, doc)

            def retire(path):
                if path.exists():
                    shutil.move(str(path), root / ("retired-" + path.name))

            with snapshot_store() as objects, patch.object(cache, "trash", side_effect=retire):
                cache.publish("html")
                prefix, fingerprint, _ = cache.identity()
                pointer = f"{prefix}/html/{fingerprint}/current.json"
                sha = json.loads(objects[pointer])["sha256"]
                self.assertEqual(set(objects), {f"{prefix}/objects/{sha}.tar.gz", pointer})
                self.assertTrue(cache.restore("html"))
                self.assertEqual((doc / "Qatlib.html").read_text(), "raw API\n")
                key = next(k for k in objects if k.endswith(".tar.gz"))
                objects[key] = b"corrupt"
                with self.assertRaisesRegex(RuntimeError, "checksum"):
                    cache.restore("html")
                self.assertTrue((doc / "Qatlib.html").is_file())
                objects.clear()
                self.assertFalse(cache.restore("html"))

    def test_public_source_links_follow_lean_edits_and_survive_a_metadata_only_commit(self):
        with fixture(), patch.dict(os.environ, {"DOCS_PUBLIC_CHECKOUT": "true"}):
            def commit():
                subprocess.run(["git", "add", "."], check=True)
                subprocess.run(["git", "-c", "user.name=Docs", "-c", "user.email=docs@example.org",
                                "commit", "-qm", "Fixture"], check=True)
                return subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()

            source = commit()
            key = cache.identity()
            Path("bibliography.json").write_text("{}")
            self.assertNotEqual(commit(), source)
            self.assertEqual(cache.identity(), key)
            analysis_files()
            with cache.database(cache.BUILD / "api-docs.db") as conn:
                cache.normalize_analysis(conn)
                link = conn.execute("SELECT source_url FROM modules WHERE name='Qatlib.Example'").fetchone()[0]
            self.assertEqual(link, f"https://github.com/{cache.REPO}/blob/{source}/Qatlib/Example.lean")
            Path("Qatlib/Example.lean").write_text("def example := 2")
            new_source = commit()
            self.assertEqual(cache.public_source_commit(), new_source)
            self.assertNotEqual(cache.identity()[1], key[1])
            self.assertEqual(cache.identity()[2], key[2])

    def test_interrupted_analysis_resumes_only_the_exact_valid_local_pair(self):
        with fixture(), patch.object(cache, "restore", return_value=False) as remote:
            cache.prepare_analysis(cold=True)
            analysis_files()
            db = cache.BUILD / "api-docs.db"
            before = db.stat().st_ino
            cache.prepare_analysis(cold=False)
            remote.assert_not_called()
            self.assertEqual(db.stat().st_ino, before)
            (cache.BUILD / "doc-data/Gone.doc").touch()
            cache.prepare_analysis(cold=False)
            remote.assert_called_once_with("analysis")
            self.assertFalse(db.exists())

    def test_cold_or_changed_input_cannot_reuse_old_analysis(self):
        for cold in [False, True]:
            with self.subTest(cold=cold), fixture(), patch.object(cache, "restore", return_value=False) as remote:
                cache.prepare_analysis(cold=True)
                analysis_files()
                if not cold:
                    (cache.BUILD / "analysis-input.sha256").write_text("obsolete")
                cache.prepare_analysis(cold=cold)
                self.assertEqual(remote.call_count, int(not cold))
                self.assertFalse((cache.BUILD / "api-docs.db").exists())

    def test_analysis_backup_includes_wal_and_only_analysis_markers(self):
        with fixture() as root:
            cache.BUILD.mkdir(parents=True)
            data = cache.BUILD / "doc-data"
            data.mkdir()
            for name in ("Qatlib.Example.doc", "Qatlib.Example.doc.trace", "core-Init.doc",
                         "references.json", "Qatlib--library.docs_built", "backrefs-old.json"):
                (data / name).write_text(name)
            (data / "Qatlib.Example.doc.trace").write_text(json.dumps(
                {"schemaVersion": "2025-09-10", "depHash": "0123456789abcdef"}))
            connection = sqlite3.connect(cache.BUILD / "api-docs.db")
            connection.execute("PRAGMA journal_mode=WAL")
            connection.execute("CREATE TABLE modules(name TEXT PRIMARY KEY, source_url TEXT)")
            connection.execute("INSERT INTO modules VALUES ('Qatlib.Example', 'old-url')")
            connection.commit()
            with snapshot_store() as objects:
                cache.publish("analysis")
            connection.close()
            self.assertTrue(next(reversed(objects)).endswith("/current.json"))
            prefix, _, compatible = cache.identity()
            pointer = f"{prefix}/analysis/{compatible}/current.json"
            key = f'{prefix}/objects/{json.loads(objects[pointer])["sha256"]}.tar.gz'
            self.assertEqual(set(objects), {key, pointer})
            archive = objects[key]
            with tarfile.open(fileobj=io.BytesIO(archive), mode="r:gz") as tar:
                names = tar.getnames()
                self.assertIn("doc-data/Qatlib.Example.doc.trace", names)
                self.assertNotIn("doc-data/Qatlib--library.docs_built", names)
                self.assertNotIn("doc-data/backrefs-old.json", names)
                tar.extractall(root / "backup", filter="data")
            with cache.database(root / "backup/api-docs.db") as backup:
                self.assertEqual(backup.execute("PRAGMA quick_check").fetchone(), ("ok",))
                url, = backup.execute("SELECT source_url FROM modules").fetchone()
                self.assertEqual(url, f"https://github.com/{cache.REPO}/blob/main/Qatlib/Example.lean")

    def test_analysis_traces_drop_working_paths_without_changing_dependency_hashes(self):
        with fixture() as root, snapshot_store() as objects:
            analysis_files()
            data = cache.BUILD / "doc-data"
            repo = "qatlib-" + "staging"
            workspace = "/" + "/".join(("home", "runner", "work", repo, repo))
            meta = {"schemaVersion": "2025-09-10", "depHash": "0123456789abcdef",
                    "inputs": [[workspace + "/module.olean", "fedcba9876543210"]],
                    "log": [{"level": "info", "message": workspace + "/module.lean"}],
                    "outputs": {"path": workspace + "/marker"}, "synthetic": False}
            names = ("QuantumInfo.ForMathlib.LinearEquiv.doc.trace", "core-Init.doc.trace",
                     "references.json.trace")
            for name in names:
                (data / name).write_text(json.dumps(meta))
            with self.assertRaisesRegex(RuntimeError, "private URL or machine path"):
                cache.verify_public([data])
            cache.publish("analysis")
            archive = next(value for key, value in objects.items() if key.endswith(".tar.gz"))
            with tarfile.open(fileobj=io.BytesIO(archive), mode="r:gz") as tar:
                tar.extractall(root / "backup", filter="data")
            cache.verify_public([root / "backup"])
            for name in names:
                self.assertEqual(json.loads((root / "backup/doc-data" / name).read_text()),
                                 {"schemaVersion": meta["schemaVersion"], "depHash": meta["depHash"]})
                # Publication sanitizes the copy and leaves local trace logs intact.
                self.assertEqual(json.loads((data / name).read_text()), meta)

    def test_analysis_trace_schema_changes_fail_before_upload(self):
        for meta in ("not JSON", '{"schemaVersion": "future", "depHash": "0123456789abcdef"}',
                     '{"schemaVersion": "2025-09-10", "depHash": "bad"}'):
            with self.subTest(meta=meta), fixture():
                analysis_files()
                (cache.BUILD / "doc-data/Qatlib.Example.doc.trace").write_text(meta)
                with patch.object(cache, "put") as upload:
                    with self.assertRaisesRegex(RuntimeError, "Lake analysis trace"):
                        cache.publish("analysis")
                    upload.assert_not_called()

    def test_database_and_html_publication_still_reject_machine_paths(self):
        with fixture() as root:
            analysis_files()
            api_files(root, cache.BUILD / "doc")
            private_path = "/" + "/".join(("home", "runner", "workspace"))
            with cache.database(cache.BUILD / "api-docs.db") as connection:
                connection.execute("INSERT INTO modules VALUES ('QuantumInfo.Example', ?)", (private_path,))
            (cache.BUILD / "doc/index.html").write_text(private_path)
            with patch.object(cache, "put") as upload:
                for kind in ("analysis", "html"):
                    with self.subTest(kind=kind), self.assertRaisesRegex(RuntimeError, "private URL or machine path"):
                        cache.publish(kind)
                upload.assert_not_called()

    def test_prune_commits_cascade_before_checkpoint_and_removes_stale_traces(self):
        with fixture() as root:
            cache.BUILD.mkdir(parents=True)
            data = cache.BUILD / "doc-data"
            data.mkdir()
            for name in ("Qatlib.Removed.doc", "Qatlib.Removed.doc.trace", "Qatlib.Example.doc"):
                (data / name).write_text("marker")
            with cache.database(cache.BUILD / "api-docs.db") as connection:
                connection.execute("PRAGMA journal_mode=WAL")
                connection.execute("CREATE TABLE modules(name TEXT PRIMARY KEY, source_url TEXT)")
                connection.execute("CREATE TABLE children(module TEXT REFERENCES modules(name) ON DELETE CASCADE)")
                connection.executemany("INSERT INTO modules(name) VALUES (?)", [("Qatlib.Removed",), ("Qatlib.Example",)])
                connection.execute("INSERT INTO children VALUES ('Qatlib.Removed')")

            def retire(path):
                shutil.move(str(path), root / path.name)

            with patch.object(cache, "trash", side_effect=retire):
                cache.prune()
            with cache.database(cache.BUILD / "api-docs.db") as connection:
                self.assertEqual(connection.execute("SELECT name FROM modules").fetchall(), [("Qatlib.Example",)])
                self.assertEqual(connection.execute("SELECT * FROM children").fetchall(), [])
            self.assertFalse((data / "Qatlib.Removed.doc.trace").exists())
            self.assertTrue((data / "Qatlib.Example.doc").exists())

    def test_busy_checkpoint_is_rejected(self):
        connection = unittest.mock.Mock()
        connection.execute.return_value.fetchone.return_value = (1, 10, 0)
        with self.assertRaisesRegex(RuntimeError, "busy"):
            cache.checkpoint(connection)
        connection.commit.assert_called_once()
        self.assertEqual(connection.method_calls[0][0], "commit")

    def test_upload_failure_does_not_publish_pointer(self):
        with fixture() as root:
            api_files(root, cache.BUILD / "doc")
            with patch.object(cache, "put", side_effect=RuntimeError("upload failed")) as upload:
                with self.assertRaisesRegex(RuntimeError, "upload failed"):
                    cache.publish("html")
                self.assertEqual(upload.call_count, 1)
                self.assertIn("/objects/", upload.call_args.args[0])
                self.assertTrue(upload.call_args.args[0].endswith(".tar.gz"))

    def test_archives_are_deterministic_across_file_metadata_and_creation_order(self):
        with fixture() as root, snapshot_store() as objects:
            doc = cache.BUILD / "doc"
            api_files(root, doc)
            shutil.move(str(doc / "Qatlib.html"), root / "original-Qatlib.html")
            os.link(doc / "index.html", doc / "Qatlib.html")
            cache.publish("html")
            key = next(k for k in objects if k.endswith(".tar.gz"))
            first = objects[key]
            # Recreate identical files with a different order, modes, times and inodes.
            shutil.move(str(doc), root / "old-doc")
            for old in sorted((root / "old-doc").rglob("*"), reverse=True):
                target = doc / old.relative_to(root / "old-doc")
                if old.is_file():
                    target.parent.mkdir(parents=True, exist_ok=True)
                    target.write_bytes(old.read_bytes())
                    target.chmod(0o600)
                    os.utime(target, (123456789, 123456789))
            cache.publish("html")
            self.assertEqual(first, objects[key])
            self.assertEqual(int.from_bytes(first[4:8], "little"), 0)
            self.assertFalse(first[3] & 8)  # No gzip filename header.
            with tarfile.open(fileobj=io.BytesIO(first), mode="r:gz") as tar:
                self.assertEqual(tar.getnames(), sorted(tar.getnames()))
                for member in tar.getmembers():
                    self.assertEqual((member.mtime, member.uid, member.gid, member.uname, member.gname),
                                     (0, 0, 0, "", ""))

    def test_old_analysis_layouts_restore_without_modifying_remote_archives(self):
        for direct in (True, False):
            with self.subTest(direct=direct), fixture() as root, snapshot_store() as objects:
                analysis_files()
                cache.publish("analysis")
                prefix, _, compatible = cache.identity()
                base = f"{prefix}/analysis/{compatible}"
                metadata = objects.pop(f"{base}/current.json")
                sha = json.loads(metadata)["sha256"]
                objects[f"{base}/latest.json"] = metadata
                if direct:
                    objects[f"{base}/latest.tar.gz"] = objects.pop(f"{prefix}/objects/{sha}.tar.gz")
                before = dict(objects)
                shutil.move(str(cache.BUILD), root / "previous")
                self.assertTrue(cache.restore("analysis"))
                self.assertEqual(objects, before)
                if direct:
                    # A corrupt direct archive must not be rescued by a stale fallback.
                    objects[f"{prefix}/objects/{sha}.tar.gz"] = objects[f"{base}/latest.tar.gz"]
                    objects[f"{base}/latest.tar.gz"] = b"corrupt"
                    with self.assertRaisesRegex(RuntimeError, "checksum"):
                        cache.restore("analysis")
                self.assertEqual((cache.BUILD / "doc-data/Qatlib.Example.doc").read_text(), "analysis marker")

    def test_interrupted_pointer_update_restores_last_successful_analysis(self):
        with fixture() as root, snapshot_store() as objects:
            analysis_files()
            cache.publish("analysis")
            prefix, _, compatible = cache.identity()
            pointer = f"{prefix}/analysis/{compatible}/current.json"
            original = objects[pointer]
            marker = cache.BUILD / "doc-data/Qatlib.Example.doc"
            marker.write_text("a later analysis")
            def interrupt(key, path):
                if key == pointer:
                    raise RuntimeError("interrupted before pointer update")
                objects[key] = path.read_bytes()
            with patch.object(cache, "put", side_effect=interrupt):
                with self.assertRaisesRegex(RuntimeError, "interrupted"):
                    cache.publish("analysis")
            self.assertEqual(original, objects[pointer])
            shutil.move(str(cache.BUILD), root / "later-build")
            self.assertTrue(cache.restore("analysis"))
            self.assertEqual(marker.read_text(), "analysis marker")

    def test_corruption_in_current_analysis_preserves_local_pair(self):
        with fixture(), snapshot_store() as objects:
            analysis_files()
            cache.publish("analysis")
            key = next(k for k in objects if k.endswith(".tar.gz"))
            objects[key] = b"corrupt"
            before = (cache.BUILD / "api-docs.db").read_bytes()
            with patch.object(cache, "trash") as retire:
                with self.assertRaisesRegex(RuntimeError, "checksum"):
                    cache.restore("analysis")
                retire.assert_not_called()
            self.assertEqual((cache.BUILD / "api-docs.db").read_bytes(), before)
            self.assertTrue((cache.BUILD / "doc-data/Qatlib.Example.doc").is_file())

    def test_upload_readback_failure_preserves_metadata_for_both_kinds(self):
        for kind in ("html", "analysis"):
            with self.subTest(kind=kind), fixture() as root, snapshot_store() as objects:
                api_files(root, cache.BUILD / "doc")
                if kind == "analysis":
                    # The HTML fixture has already created the build directory.
                    shutil.move(str(cache.BUILD), root / "html-build")
                    analysis_files()
                cache.publish(kind)
                metadata = {k: v for k, v in objects.items() if k.endswith(".json")}
                for invalid in (None, b"corrupt"):
                    def download(key, path):
                        if invalid is None:
                            return False
                        path.write_bytes(invalid)
                        return True

                    with patch.object(cache, "get", side_effect=download), patch.object(cache, "put") as upload:
                        with self.assertRaisesRegex(RuntimeError, "checksum verification"):
                            cache.publish(kind)
                        self.assertEqual(upload.call_count, 1)
                        self.assertTrue(upload.call_args.args[0].endswith(".tar.gz"))
                    self.assertEqual(metadata, {k: v for k, v in objects.items() if k.endswith(".json")})

    def test_schema_changes_fail_with_upgrade_instructions_before_mutation(self):
        schemas = ("name TEXT PRIMARY KEY", "name INTEGER PRIMARY KEY, source_url TEXT",
                   "name TEXT, source_url TEXT", "name TEXT PRIMARY KEY, source_url BLOB",
                   "name TEXT PRIMARY KEY, source_url TEXT NOT NULL",
                   "name TEXT PRIMARY KEY, source_url TEXT DEFAULT ''",
                   "name TEXT PRIMARY KEY, source_url TEXT, extra TEXT")
        for columns in schemas:
            with self.subTest(columns=columns), fixture():
                cache.BUILD.mkdir(parents=True)
                with cache.database(cache.BUILD / "api-docs.db") as connection:
                    connection.execute(f"CREATE TABLE modules({columns})")
                before = (cache.BUILD / "api-docs.db").read_bytes()
                with patch.object(cache, "put") as upload, patch.object(cache, "trash") as retire:
                    for operation in (cache.prune, lambda: cache.publish("analysis")):
                        with self.assertRaisesRegex(RuntimeError, "After a Lean/doc-gen4 upgrade"):
                            operation()
                    upload.assert_not_called()
                    retire.assert_not_called()
                self.assertEqual((cache.BUILD / "api-docs.db").read_bytes(), before)

    def test_schema_guard_requires_cascading_deletes(self):
        with cache.database(":memory:") as connection:
            connection.execute("CREATE TABLE modules(name TEXT PRIMARY KEY, source_url TEXT)")
            connection.execute("CREATE TABLE child(module TEXT REFERENCES modules(name))")
            with self.assertRaisesRegex(RuntimeError, "ON DELETE CASCADE"):
                cache.assert_analysis_schema(connection)

    def test_invalid_analysis_contents_leave_local_pair_untouched(self):
        for invalid in ("schema", "markers"):
            with self.subTest(invalid=invalid), fixture() as root, snapshot_store() as objects:
                analysis_files()
                cache.publish("analysis")
                key = next(k for k in objects if k.endswith(".tar.gz"))
                unpacked = root / "changed"
                with tarfile.open(fileobj=io.BytesIO(objects[key]), mode="r:gz") as tar:
                    tar.extractall(unpacked, filter="data")
                if invalid == "schema":
                    with cache.database(unpacked / "api-docs.db") as connection:
                        connection.execute("ALTER TABLE modules RENAME COLUMN source_url TO url")
                else:
                    shutil.move(str(unpacked / "doc-data"), root / "retired-markers")
                archive = root / "changed.tar.gz"
                with tarfile.open(archive, "w:gz") as tar:
                    for path in unpacked.iterdir():
                        tar.add(path, arcname=path.name)
                prefix, _, compatible = cache.identity()
                objects[f"{prefix}/objects/{cache.digest(archive)}.tar.gz"] = archive.read_bytes()
                meta_key = f"{prefix}/analysis/{compatible}/current.json"
                meta = json.loads(objects[meta_key])
                meta["sha256"] = cache.digest(archive)
                objects[meta_key] = json.dumps(meta).encode()
                before = (cache.BUILD / "api-docs.db").read_bytes()
                with patch.object(cache, "trash") as retire:
                    with self.assertRaisesRegex(RuntimeError, "schema|doc-data markers"):
                        cache.restore("analysis")
                    retire.assert_not_called()
                self.assertEqual((cache.BUILD / "api-docs.db").read_bytes(), before)
                self.assertTrue((cache.BUILD / "doc-data/Qatlib.Example.doc").is_file())

    def test_archive_rejects_traversal_and_symlinks(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name, kind in (("../escape", tarfile.REGTYPE), ("link", tarfile.SYMTYPE)):
                archive = root / "unsafe.tar.gz"
                with tarfile.open(archive, "w:gz") as tar:
                    member = tarfile.TarInfo(name)
                    member.type = kind
                    member.linkname = "outside"
                    tar.addfile(member)
                with self.assertRaisesRegex(RuntimeError, "Unsafe"):
                    cache.extract(archive, root / "out")

    def test_publication_rejects_private_urls_and_machine_paths(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "example.html"
            for value in ("qatlib-" + "dev", "/" + "home" + "/someone/workspace"):
                path.write_text(value)
                with self.assertRaisesRegex(RuntimeError, "private URL or machine path"):
                    cache.verify_public([path])

    def test_incomplete_api_fails_and_nested_portal_links_are_checked(self):
        with fixture() as root:
            doc = root / "raw"
            api_files(root, doc)
            self.assertEqual(build_site.verify_docgen(root, doc), [])
            shutil.move(str(doc / "Qatlib/Example.html"), root / "retired.html")
            self.assertIn("Qatlib/Example.html", " ".join(build_site.verify_docgen(root, doc)))
            with self.assertRaisesRegex(RuntimeError, "Incomplete"):
                build_site.build_site(root, root / "out", doc, False, False, True)
            nested = root / "out/units"
            nested.mkdir(parents=True)
            (nested / "example.html").write_text('<a href="missing.html">broken</a>')
            self.assertEqual(len(build_site.verify_portal_links(root / "out")), 1)

    def test_repeated_links_are_reported_per_page_and_rechecked_on_the_next_build(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "docs").mkdir()
            (root / "docs/Example.html").write_text('<a href="not-checked-by-portal">API</a>')
            for name in ("a.html", "b.html"):
                (root / name).write_text('<a href="two%20words/?a=b#top">shared</a>')
            self.assertEqual(len(build_site.verify_portal_links(root)), 2)
            (root / "two words").mkdir()
            (root / "two words/index.html").write_text("now available")
            self.assertEqual(build_site.verify_portal_links(root), [])

    def test_source_inventory_reuses_only_unchanged_paths_and_bytes(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            src = root / "Qatlib/Papers/Test"
            src.mkdir(parents=True)
            a, b = src / "A.lean", src / "B.lean"
            a.write_bytes(b"module\r\npublic theorem a : True := trivial\r\n")
            b.write_text("module\npublic theorem b : True := trivial\n")
            expected = build_site.scan_catalog_sources(root)
            with patch.dict(os.environ, {"QATLIB_DOCS_SOURCE_CACHE": str(root / "inventory.sqlite")}), \
                    patch.object(build_site, "_parse_modules", wraps=build_site._parse_modules) as parse:
                self.assertEqual(expected, build_site.scan_catalog_sources(root))
                self.assertEqual(len(parse.call_args.args[0]), 2)
                (root / "extra-metadata.json").write_text("{}")
                self.assertEqual(expected, build_site.scan_catalog_sources(root))
                self.assertEqual(parse.call_args.args[0], [])
                a.write_text("module\npublic theorem changed : True := trivial\n")
                changed = build_site.scan_catalog_sources(root)
                self.assertEqual(parse.call_args.args[0], [(a, root)])
                self.assertNotEqual(changed, expected)
                b.rename(src / "Moved.lean")
                moved = build_site.scan_catalog_sources(root)
                self.assertEqual(parse.call_args.args[0], [(src / "Moved.lean", root)])
            self.assertEqual(moved, build_site.scan_catalog_sources(root))
            with sqlite3.connect(root / "inventory.sqlite") as db:
                self.assertEqual(db.execute("SELECT count(*) FROM modules").fetchone()[0], 2)

    def test_checked_in_lock_matches_root_dependencies(self):
        root = json.loads((SOURCE / "lake-manifest.json").read_text())
        docs = json.loads((SOURCE / "docbuild/lake-manifest.json").read_text())
        locked = {p["name"]: p for p in docs["packages"]}
        for package in root["packages"]:
            self.assertEqual(locked[package["name"]]["rev"], package["rev"])

    def test_build_retries_partial_cache_transfers_in_the_same_directory(self):
        workflow = (SOURCE / ".github/workflows/build.yml").read_text()
        step = workflow.split("      - name: Fetch Mathlib, Physlib, and Qatlib caches\n", 1)[1]
        command = textwrap.dedent(step.split("        run: |\n", 1)[1].split("\n      - name:", 1)[0])
        command = (command.replace("${{ steps.check_r2.outputs.found }}", "true")
                   .replace("${{ github.workspace }}", "$PWD")
                   .replace("${{ steps.check_r2.outputs.mapping }}", "mapping"))
        lake = """#!/bin/sh
echo "$1" >> "$RUNNER_TEMP/calls"
if [ "$1" = exe ]; then exit "$UPSTREAM_EXIT"; fi
if [ ! -f "$LAKE_CACHE_DIR/first-object" ]; then
  touch "$LAKE_CACHE_DIR/first-object"
  exit 55
fi
exit "$RETRY_EXIT"
"""
        for upstream, retry, result, calls in ((0, 0, 0, ["exe", "cache", "cache"]),
                                                (0, 55, 55, ["exe", "cache", "cache", "cache"]),
                                                (1, 0, 1, ["exe"])):
            with self.subTest(upstream=upstream, retry=retry), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                for name, script in (("lake", lake), ("sleep", "#!/bin/sh\nexit 0\n")):
                    (root / name).write_text(script)
                    (root / name).chmod(0o755)
                env = {**os.environ, "PATH": directory + os.pathsep + os.environ["PATH"],
                       "LAKE_CACHE_DIR": str(root / "cache"), "RUNNER_TEMP": directory,
                       "CACHE_REPO": "quantum-atlas-ai/qatlib", "UPSTREAM_EXIT": str(upstream),
                       "RETRY_EXIT": str(retry)}
                run = subprocess.run(["bash", "-c", command], cwd=root, env=env, capture_output=True)
                self.assertEqual(run.returncode, result, run.stderr)
                self.assertEqual((root / "calls").read_text().splitlines(), calls)

    def test_selector_covers_all_build_triggers(self):
        workflow = (SOURCE / ".github/workflows/docs.yml").read_text()
        selector = workflow.split("          patterns = ", 1)[1].split("          run = True", 1)[0]
        patterns = ast.literal_eval(selector.strip())
        build = (SOURCE / ".github/workflows/build.yml").read_text()
        paths = build.split("paths: &build-paths\n", 1)[1].split("  pull_request:", 1)[0]
        expected = [line.split("'", 2)[1] for line in paths.splitlines() if "- '" in line]
        self.assertEqual(set(patterns), set(expected))
        build_selector = build.split("          patterns = ", 1)[1].split("          build = True", 1)[0]
        self.assertEqual(set(ast.literal_eval(build_selector.strip())), set(expected))

    def test_build_selection_and_required_result_for_documentation_and_lean_changes(self):
        workflow = (SOURCE / ".github/workflows/build.yml").read_text()
        self.assertNotIn("paths:", workflow.split("  pull_request:", 1)[1].split("  workflow_dispatch:", 1)[0])
        selector = workflow.split("          python3 - <<'PY'\n", 1)[1].split("          PY\n", 1)[0]
        gate = workflow.split("      - name: Report required build result\n", 1)[1].split("        run: |\n", 1)[1]
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "output"
            for changes, required in (
                    (b"M\0README.md\0M\0CHANGELOG.md\0A\0docs/design.md\0", False),
                    (b"M\0README.md\0D\0Qatlib/Example.lean\0", True),
                    (b"M\0verification/QatlibTests/PublicModuleInterface.lean\0", True),
                    (b"A\0verification/QatlibTests/NewConsumer.lean\0", True),
                    (b"M\0verification/QatlibTests.lean\0", True),
                    (b"M\0docbuild/lakefile.toml\0", True),
                    (b"M\0scripts/docs_cache.py\0", True),
                    (b"R100\0Qatlib/Example.lean\0docs/Example.lean\0", True),
                    (b"R095\0docs/Example.lean\0Qatlib/Example.lean\0", True),
                    (b"R100\0README.md\0docs/new\nname.md\0", False),
                    (b"C100\0docs/Example.lean\0verification/Example.lean\0", True),
            ):
                with self.subTest(changes=changes), patch.dict(os.environ, {
                        "EVENT_NAME": "pull_request", "BASE_SHA": "base", "GITHUB_OUTPUT": str(output)}), \
                        patch.object(subprocess, "check_output", return_value=changes) as diff:
                    output.write_text("")
                    exec(compile(textwrap.dedent(selector), "build-selector", "exec"), {})
                    self.assertEqual(output.read_text(), f"build={str(required).lower()}\n")
                    self.assertEqual(diff.call_args.args[0][-1], "base...HEAD")
                    self.assertIn("--name-status", diff.call_args.args[0])
            for selected, required, result, success in (
                    ("success", "false", "skipped", True),
                    ("success", "true", "success", True),
                    ("success", "true", "failure", False),
                    ("success", "true", "cancelled", False),
                    ("failure", "false", "skipped", False),
                    ("success", "", "skipped", False)):
                with self.subTest(selected=selected, required=required, result=result):
                    process = subprocess.run(["bash", "-c", textwrap.dedent(gate)],
                                             env={**os.environ, "SELECT_RESULT": selected,
                                                  "BUILD_REQUIRED": required, "BUILD_RESULT": result},
                                             capture_output=True, text=True)
                    self.assertEqual(process.returncode == 0, success, process.stderr)

    def test_build_rejects_root_lakefile_lean_before_selection(self):
        workflow = (SOURCE / ".github/workflows/build.yml").read_text()
        selector = workflow.split("          python3 - <<'PY'\n", 1)[1].split("          PY\n", 1)[0]
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lakefile.toml").touch()
            (root / "lakefile.lean").touch()
            output = root / "output"
            for event in ("pull_request", "push", "workflow_dispatch"):
                with self.subTest(event=event):
                    process = subprocess.run(
                        [sys.executable, "-c", textwrap.dedent(selector)], cwd=root,
                        env={**os.environ, "EVENT_NAME": event, "GITHUB_OUTPUT": str(output)},
                        capture_output=True, text=True,
                    )
                    self.assertNotEqual(process.returncode, 0)
                    self.assertIn("Root lakefile.lean is unsupported. Use lakefile.toml instead.", process.stderr)
                    self.assertFalse(output.exists())

    def test_git_rename_out_of_verification_routes_through_build(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for source in ("before/verification/Consumer.lean", "after/docs/Consumer.lean"):
                path = root / source
                path.parent.mkdir(parents=True)
                path.write_text("def exampleValue : Nat := 0\n")
            output = root / "output"
            for workflow, event, expected in (
                    ("build", "pull_request", "build=true\n"),
                    ("docs", "push", "run=false\n"),
            ):
                with self.subTest(workflow=workflow):
                    text = (SOURCE / f".github/workflows/{workflow}.yml").read_text()
                    selector = text.split("          python3 - <<'PY'\n", 1)[1].split("          PY\n", 1)[0]
                    ref_count = 1 if event == "pull_request" else 2

                    def diff(args):
                        # Run Git's real diff with two directory trees in place of two commits.
                        result = subprocess.run(
                            [*args[:2], "--no-index", *args[2:-ref_count], "before", "after"],
                            cwd=root, capture_output=True,
                        )
                        self.assertEqual(result.returncode, 1, result.stderr)
                        if workflow == "build":
                            self.assertTrue(result.stdout.startswith(b"R100\0"), result.stdout)
                        return b"\0".join(field.removeprefix(b"before/").removeprefix(b"after/")
                                           for field in result.stdout.split(b"\0"))

                    output.write_text("")
                    with patch.dict(os.environ, {
                        "EVENT_NAME": event, "BASE_SHA": "base", "BEFORE": "before",
                        "AFTER": "after", "GITHUB_OUTPUT": str(output),
                    }), patch.object(subprocess, "check_output", side_effect=diff):
                        exec(compile(textwrap.dedent(selector), f"{workflow}-selector", "exec"), {})
                    self.assertEqual(output.read_text(), expected)

    def test_docs_miss_generates_on_hosted_runners_and_changelog_triggers_docs(self):
        workflow = (SOURCE / ".github/workflows/docs.yml").read_text()
        self.assertIn("- 'CHANGELOG.md'", workflow.split("  workflow_run:", 1)[0])
        for name in ("Install elan on analysis cache miss",
                     "Generate incrementally and publish snapshots when credentials are available"):
            step = workflow.split(f"      - name: {name}\n", 1)[1].split("      - ", 1)[0]
            self.assertIn("if: steps.html.outputs.hit != 'true'\n", step)
            self.assertNotIn("runner.environment", step)
        self.assertNotIn("Require prebuilt HTML on hosted runners", workflow)

    def test_stage_records_stalls_and_preserves_a_command_failure(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            cmd = [sys.executable, "-c", "import time; time.sleep(.7); raise SystemExit(13)"]
            self.assertEqual(docs_stage.monitor("waiting", cmd, root, interval=.1, stall=.2), 13)
            rows = [json.loads(line) for line in (root / "waiting.jsonl").read_text().splitlines()]
            self.assertEqual(rows[0]["event"], "start")
            self.assertEqual(sum(row["event"] == "no-observed-progress" for row in rows), 1)
            self.assertEqual(rows[-1]["exit_code"], 13)
            self.assertIn("disk_free_mib", rows[0])

    def test_prewarm_requires_the_configured_private_repository_main_and_published_input(self):
        workflow = (SOURCE / ".github/workflows/docs.yml").read_text()
        guard = workflow.split("      - name: Check rehearsal revision", 1)[1]
        guard = textwrap.dedent(guard.split("        run: |\n", 1)[1].split("\n      - ", 1)[0])
        apply = workflow.split("      - name: Apply candidate tools", 1)[1]
        boundary = apply.split("          if [[", 1)[1].split("          fi", 1)[0]
        self.assertIn('git merge-base --is-ancestor "$TARGET_SHA" refs/remotes/origin/main', boundary)
        self.assertIn("TRUSTED_PREWARM: ${{ github.event.repository.private && "
                      "vars.QATLIB_DOCS_PREWARM_REPOSITORY_ID != '' && "
                      "github.repository_id == vars.QATLIB_DOCS_PREWARM_REPOSITORY_ID }}", workflow)
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for trusted, ref, revision, publish, expected in (
                ("true", "main", "a"*40, "true", 0),
                ("false", "main", "a"*40, "true", 1),
                ("true", "test", "a"*40, "true", 1),
                ("true", "main", "", "true", 1),
                ("true", "test", "a"*40, "false", 0),
            ):
                env = dict(os.environ, TRUSTED_PREWARM=trusted,
                           GITHUB_REF="refs/heads/"+ref, REPLAY_RELEASE=revision,
                           PUBLISH_REPLAY=publish, TARGET_SHA=revision or "b"*40,
                           GITHUB_ENV=str(root/"env"))
                with self.subTest(trusted=trusted, ref=ref, publish=publish):
                    self.assertEqual(subprocess.run(["bash", "-ec", guard], env=env).returncode, expected)
        self.assertIn("github.ref == 'refs/heads/main' && (!inputs.replay_release || "
                      "(inputs.publish_replay_cache && env.TRUSTED_PREWARM == 'true'))",
                      workflow)
        deploy = workflow.split("  deploy:", 1)[1]
        self.assertIn("!inputs.replay_release", deploy.split("needs: build-docs", 1)[0])

    def test_rehearsal_deadline_preserves_interrupted_stage_telemetry(self):
        workflow = (SOURCE / ".github/workflows/docs.yml").read_text()
        block = workflow.split("      - name: Generate incrementally", 1)[1]
        command = textwrap.dedent(block.split("        run: |\n", 1)[1].split("\n      - ", 1)[0])
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "scripts").mkdir()
            script = root / "scripts/build_docs.sh"
            monitor = SOURCE / "scripts/docs_stage.py"
            script.write_text(f'exec "{sys.executable}" "{monitor}" docInfo sleep 30\n')
            env = dict(os.environ, RUNNER_TEMP=directory)
            # Bash computes the absolute deadline so setup time counts toward the budget.
            ret = subprocess.run(["bash", "-ec", "export DOCS_REPLAY_DEADLINE=$(($(date +%s)+2))\n" + command],
                                 cwd=root, env=env, capture_output=True, timeout=15)
            self.assertEqual(ret.returncode, 124, ret.stderr)
            events = [json.loads(line) for line in (root / "docs-stages/docInfo.jsonl").read_text().splitlines()]
            self.assertEqual(events[-1]["interrupted_by"], "SIGTERM")
            self.assertEqual(events[-1]["event"], "finish")
            self.assertIn("io_pressure", events[0])
            script.write_text("exit 17\n")
            self.assertEqual(subprocess.run(["bash", "-ec", command], cwd=root, env=env).returncode, 17)

    def test_stage_artifact_excludes_credentials_and_reports_schema_failure(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            secret = "fixture-credential-0123456"
            cmd = [sys.executable, "-c", f"print('{secret} Database schema is outdated'); exit(1)"]
            with patch.dict(os.environ, {"LAKE_CACHE_KEY": secret}):
                self.assertEqual(docs_stage.monitor("analysis", cmd, root), 1)
            text = (root / "analysis.jsonl").read_text()
            self.assertNotIn(secret, text)
            self.assertTrue(json.loads(text.splitlines()[-1])["schema_outdated"])

    def test_read_only_docs_build_without_exact_cache_still_renders(self):
        with fixture() as root:
            calls = root / "calls.log"
            bin_dir = root / "bin"
            bin_dir.mkdir()
            programs = {
                "git": '#!/bin/bash\nif [ "$1" = rev-parse ]; then echo fixture-hash; fi\n',
                "curl": '#!/bin/bash\nexit 22\n',
                "lake": '#!/bin/bash\nprintf "lake %s\\n" "$*" >> "$CALLS"\n'
                        'if [ "$*" = "--no-build build Qatlib" ]; then exit 1; fi\n',
                "python3": '#!/bin/bash\nprintf "python3 %s\\n" "$*" >> "$CALLS"\n'
                           'if [[ "$1" == */docs_stage.py ]]; then exec "$REAL_PYTHON" "$@"; fi\n'
                           'if [ "$1" = scripts/docs_cache.py ] || [ "$1" = scripts/build_dependency_graph.py ]; then exit 0; fi\nexit 1\n',
            }
            for name, content in programs.items():
                path = bin_dir / name
                path.write_text(content)
                path.chmod(0o755)
            env = {key: value for key, value in os.environ.items() if key != "LAKE_CACHE_KEY"}
            env.update(PATH=f"{bin_dir}:{env['PATH']}", LEAN_NUM_THREADS="2", CALLS=str(calls),
                       REAL_PYTHON=sys.executable, RUNNER_TEMP=str(root), DOCS_PACKAGE_CACHE=str(root),
                       GITHUB_STEP_SUMMARY=str(root / "summary"))
            result = subprocess.run(["bash", str(SOURCE / "scripts/build_docs.sh")],
                                    env=env, capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            commands = calls.read_text()
            for expected in ("lake --fail-fast build --wfail Qatlib", "restore-analysis", "prune",
                             "normalize-analysis", "verify-html",
                             "python3 scripts/build_dependency_graph.py --output-dir docbuild/.lake/build/doc",
                             "@Qatlib/+Qatlib:docInfo", "@Qatlib/Qatlib:docs"):
                self.assertIn(expected, commands)
            self.assertNotIn("publish-", commands)
            self.assertLess(commands.index("normalize-analysis"), commands.index("@Qatlib/Qatlib:docs"))

    def test_lake_restores_missing_private_part_in_a_persistent_build(self):
        with fixture() as directory:
            root = directory / "lake-project"
            root.mkdir()
            shutil.copyfile(SOURCE / "lean-toolchain", root / "lean-toolchain")
            (root / "lakefile.toml").write_text(
                'name = "Fixture"\nplatformIndependent = true\n'
                '[[lean_lib]]\nname = "Fixture"\nrequiresModuleSystem = true\n')
            (root / "Fixture.lean").write_text("module\npublic theorem sample : True := trivial\n")
            env = {key: value for key, value in os.environ.items()
                   if key not in {"ELAN_TOOLCHAIN", "LAKE_CONFIG", "LAKE_PKG_URL_MAP"}}
            env.update(LAKE_CACHE_DIR=str(root / "lake-cache"),
                       LAKE_ARTIFACT_CACHE="true", LAKE_RESTORE_ARTIFACTS="false")

            def lake(*args):
                result = subprocess.run(["lake", *args], cwd=root, env=env,
                                        capture_output=True, text=True)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

            lake("build", "Fixture", "-o", "outputs.jsonl")
            env.pop("LAKE_ARTIFACT_CACHE")
            env["LAKE_RESTORE_ARTIFACTS"] = "true"
            lake("--no-build", "build", "Fixture")
            public = root / ".lake/build/lib/lean/Fixture.olean"
            private = public.with_suffix(".olean.private")
            expected = private.read_bytes()
            self.assertTrue(public.is_file())
            private.rename(root / "previous.olean.private")
            lake("--no-build", "build", "Fixture")
            self.assertEqual(private.read_bytes(), expected)
            self.assertTrue(public.with_suffix(".olean.server").is_file())

    def test_source_link_normalization_does_not_require_publication(self):
        with cache.database(":memory:") as connection, patch.object(cache, "put") as upload:
            connection.execute("CREATE TABLE modules(name TEXT PRIMARY KEY, source_url TEXT)")
            connection.executemany("INSERT INTO modules VALUES (?, ?)",
                                   [("Qatlib.Example", "private-url"), ("Mathlib.Example", "upstream-url")])
            cache.normalize_analysis(connection)
            self.assertEqual(dict(connection.execute("SELECT name, source_url FROM modules")), {
                "Qatlib.Example": f"https://github.com/{cache.REPO}/blob/main/Qatlib/Example.lean",
                "Mathlib.Example": "upstream-url"})
            upload.assert_not_called()

    def test_html_validation_without_publication_rejects_missing_pages_and_private_links(self):
        with fixture() as root, patch.object(cache, "put") as upload:
            api_files(root, cache.BUILD / "doc")
            cache.verify_html()
            index = cache.BUILD / "doc/index.html"
            index.write_text("qatlib-" + "dev")
            with self.assertRaisesRegex(RuntimeError, "private URL or machine path"):
                cache.verify_html()
            index.write_text("public HTML")
            shutil.move(str(cache.BUILD / "doc/Qatlib/Example.html"), root / "retired-page")
            with self.assertRaisesRegex(RuntimeError, "Incomplete"):
                cache.verify_html()
            upload.assert_not_called()


if __name__ == "__main__":
    unittest.main()
