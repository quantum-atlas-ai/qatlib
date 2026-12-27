"""The portal follows verified calendar snapshots, never floating work in progress."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import refresh_paper_sources as refresh


class Tags(unittest.TestCase):
    def test_scratch_fetch_never_starts_background_maintenance(self):
        with patch.object(refresh, "git", side_effect=["", "a"*40, "", "b"*40]) as git:
            for commit in ("a"*40, "b"*40):
                refresh.fetch(Path("bare"), "QatlibDemo", commit)
        fetches = [call.args for call in git.call_args_list if "fetch" in call.args]
        self.assertEqual(len(fetches), 2)
        self.assertTrue(all("--no-auto-maintenance" in args for args in fetches))

    def test_order_and_peeling(self):
        a, b = "a"*40, "b"*40
        refs = refresh.stable_tags("\n".join([
            f"{a} refs/tags/v2026.12.9", f"{a} refs/tags/v2026.12.10",
            f"{b} refs/tags/v2026.12.10^{{}}", f"{a} refs/tags/v4.35.0",
            f"{a} refs/tags/v2026.12.11-rc.1", f"{a} refs/tags/v2026.13.2",
            f"{a} refs/tags/v2026.12.0", f"{a} refs/heads/main"]))
        self.assertEqual(len(refs), 2)
        self.assertEqual(refresh.latest("Demo", refs, {}), ("v2026.12.10", b))
        refs["v2027.1.1"] = a
        self.assertEqual(refresh.latest("Demo", refs, {}), ("v2027.1.1", a))

    def test_reject_retag_deletion_and_missing_release(self):
        old = {"tag": "v2026.12.1", "revision": "a"*40}
        for tags in [{}, {"v2026.12.1": "b"*40}, {"v2026.12.2": "c"*40}]:
            with self.assertRaises(ValueError):
                refresh.latest("Demo", tags, old)
        with self.assertRaises(ValueError):
            refresh.remote("../other")

    def test_pinned_toolchain_with_legacy_baseline(self):
        version = "v2026.12.10"
        base = {"qatlib": "a"*40, "reference_metadata": {"tag": version, "commit": "b"*40}}
        versions = {"qatlib": {version: "a"*40}, "qatlib-metadata": {version: "b"*40}}
        pair = {"public_commit": "a"*40, "metadata_commit": "b"*40, "lean_toolchain": "lean"}
        self.assertEqual(refresh.dependency_pair(base, versions, pair), pair)
        with self.assertRaises(ValueError):
            refresh.dependency_pair(base, versions, dict(pair, metadata_commit="c"*40))
        with patch("build_live_portal.urlopen") as get:
            get.return_value.__enter__.return_value.read.return_value = b"lean-previous"
            lock = refresh.dependency_pair(base, versions, dict(pair, public_commit="d"*40))
            self.assertEqual(lock["lean_toolchain"], "lean-previous")
            self.assertEqual(lock["public_commit"], base["qatlib"])

    def test_scheduled_no_change_does_not_fetch_sources_or_redeploy(self):
        old = {"Qatlib": {}, "QatlibDemo": {"tag": "v2026.12.1", "revision": "a"*40}}
        pair = {"public_commit": "b"*40, "metadata_commit": "c"*40}
        site = {"portal_revision": "d"*40, "revision": "b"*40, "metadata": {"revision": "c"*40}}
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "sources.json"
            path.write_text(json.dumps(old))
            with patch.object(refresh, "tags", return_value={"v2026.12.1": "a"*40}), \
                    patch.object(refresh, "git", return_value="d"*40), \
                    patch.object(refresh, "previous_navigation", return_value=(site, old)), \
                    patch.object(refresh, "snapshot") as fetch:
                self.assertFalse(refresh.update(path, pair, scheduled=True))
                fetch.assert_not_called()
            self.assertEqual(json.loads(path.read_bytes()), old)

    def test_invalid_update_does_not_partially_write(self):
        old = {"Qatlib": {"revision": "b"*40},
               "QatlibDemo": {"tag": "v2026.12.1", "revision": "a"*40}}
        refs = {"v2026.12.1": "a"*40, "v2026.12.2": "c"*40}
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "sources.json"
            path.write_text(json.dumps(old))
            with patch.object(refresh, "tags", return_value=refs), \
                    patch.object(refresh, "previous_navigation", return_value=({}, old)), \
                    patch.object(refresh, "snapshot", side_effect=ValueError("bad snapshot")):
                with self.assertRaisesRegex(ValueError, "bad snapshot"):
                    refresh.update(path, {"metadata_commit": "b"*40})
            self.assertEqual(json.loads(path.read_bytes()), old)


if __name__ == "__main__":
    unittest.main()
