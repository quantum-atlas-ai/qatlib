#!/usr/bin/env python3
"""Unit tests for the lightweight interface hygiene and dependency-budget checker."""
from __future__ import annotations

from pathlib import Path
import tempfile
import unittest

import check_interface_hygiene as cih


class TestInterfaceHygiene(unittest.TestCase):
    def test_clean_foundations_leaf_passes(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            f = root / "Qatlib" / "Foundations" / "Thin" / "Good.lean"
            f.parent.mkdir(parents=True)
            f.write_text(
                "module\n"
                "public import Mathlib.LinearAlgebra.Matrix.Trace\n"
                "namespace Qatlib.Foundations.Thin\n"
                "theorem param_shift_let (x : ℝ) :\n"
                "    let f : ℝ → ℝ := fun t => t\n"
                "    f x = x := by\n"
                "  rfl\n"
                "end Qatlib.Foundations.Thin\n",
                encoding="utf-8",
            )
            rep = cih.audit_modules(root, [f], enforce_budget=True)
            self.assertTrue(rep["passed"])
            self.assertEqual(rep["warning_count"], 0)
            self.assertEqual(rep["modules"][0]["weights"], {"Q": 0, "M": 1, "P": 0})
            decls = cih.extract_public_decls(f)
            self.assertEqual(len(decls), 1)
            self.assertIn("f x = x", decls[0]["type"])

    def test_foundations_upward_import_rejected(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            c = root / "Qatlib" / "Concepts" / "Foo" / "Bar.lean"
            f = root / "Qatlib" / "Foundations" / "Bad" / "Upward.lean"
            c.parent.mkdir(parents=True)
            f.parent.mkdir(parents=True)
            c.write_text("module\n", encoding="utf-8")
            f.write_text(
                "module\n"
                "public import Qatlib.Concepts.Foo.Bar\n"
                "namespace Qatlib.Foundations.Bad\n"
                "theorem ok : True := trivial\n"
                "end Qatlib.Foundations.Bad\n",
                encoding="utf-8",
            )
            rep = cih.audit_modules(root, [f])
            self.assertFalse(rep["passed"])
            self.assertTrue(any("upward import" in e for e in rep["errors"]))

    def test_opaque_bundle_and_budget_flagged(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            f = root / "Qatlib" / "Foundations" / "Bad" / "Bundled.lean"
            f.parent.mkdir(parents=True)
            imps = "".join(f"public import Qatlib.Foundations.Dep{i}\n" for i in range(7))
            f.write_text(
                "module\n"
                + imps
                + "public import Physlib.Foo\n"
                + "namespace Qatlib.Papers.Leak\n"
                + "theorem g3_clause1 : True := trivial\n"
                + "end Qatlib.Papers.Leak\n",
                encoding="utf-8",
            )
            rep = cih.audit_modules(root, [f], max_foundations_q=5, enforce_budget=False)
            self.assertFalse(rep["passed"])
            self.assertTrue(any("Opaque bundle" in e for e in rep["errors"]))
            self.assertTrue(any("Paper namespace leak" in w for w in rep["warnings"]))
            self.assertTrue(any("Q=7" in w for w in rep["warnings"]))
            self.assertTrue(any("P=1" in w for w in rep["warnings"]))


if __name__ == "__main__":
    unittest.main()
