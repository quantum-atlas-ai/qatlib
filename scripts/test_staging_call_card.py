#!/usr/bin/env python3
"""Unit tests for Stage 1 Staging Call Card fast-export and retrieval."""
from __future__ import annotations

import gzip
import json
from pathlib import Path
import tempfile
import unittest

import staging_call_card as scc


class TestStagingCallCard(unittest.TestCase):
    def test_detect_carriers_and_bundle_flags(self):
        self.assertIn("Fin 2", scc.detect_carriers("Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ"))
        self.assertIn("Bool", scc.detect_carriers("Matrix Bool Bool ℂ"))
        self.assertIn("ZMod 2", scc.detect_carriers("Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ"))
        self.assertIn("Polymorphic Matrix", scc.detect_carriers("Matrix (A × B) (A × B) ℂ → Matrix B B ℂ"))
        self.assertIn("Ring-polymorphic", scc.detect_carriers("{R : Type*} [Ring R] → Matrix (Fin 2) (Fin 2) R"))
        self.assertTrue(scc.is_bundle_decl("Qatlib.Concepts.FiniteLocc.LOCCProgram.g3", "A ∧ B"))
        self.assertTrue(scc.is_bundle_decl("Qatlib.Concepts.Foo.bar_consumer", "True"))
        self.assertFalse(scc.is_bundle_decl("Qatlib.Foundations.Pauli.pauli_twirl", "A = B"))

    def test_incremental_staging_overlay_and_ranking(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            staging = root / "staging"
            meta = root / "meta"
            (staging / "Qatlib" / "Foundations" / "Thin").mkdir(parents=True)
            (staging / "Qatlib" / "Concepts" / "Heavy").mkdir(parents=True)

            # Thin Staging overlay file
            thin_file = staging / "Qatlib" / "Foundations" / "Thin" / "Pauli.lean"
            thin_file.write_text(
                "module\n"
                "public import Mathlib.LinearAlgebra.Matrix.Trace\n"
                "namespace Qatlib.Foundations.Thin\n"
                "/-- Exact single-qubit Pauli twirl identity on 2x2 matrices. -/\n"
                "theorem pauli_twirl (A : Matrix (Fin 2) (Fin 2) ℂ) : A = A := by rfl\n"
                "end Qatlib.Foundations.Thin\n",
                encoding="utf-8",
            )

            # Heavy bundled module in metadata
            heavy_file = staging / "Qatlib" / "Concepts" / "Heavy" / "Big.lean"
            heavy_file.write_text(
                "module\n" + "".join(f"public import Qatlib.Concepts.Dep{i}\n" for i in range(60)),
                encoding="utf-8",
            )

            oi = meta / "object-index"
            (oi / "unit").mkdir(parents=True)
            unit_payload = {
                "declarations": [
                    {
                        "fqn": "Qatlib.Concepts.Heavy.pauli_twirl_consumer",
                        "module": "Qatlib.Concepts.Heavy.Big",
                        "kind": "theorem",
                        "line": 120,
                        "type": "∀ (A : Matrix (Fin 2) (Fin 2) ℂ), A = A",
                        "note": "Bundled consumer for Pauli twirl.",
                    }
                ]
            }
            (oi / "unit" / "Heavy.json.gz").write_bytes(gzip.compress(json.dumps(unit_payload).encode()))
            (oi / "index.json").write_text(json.dumps({"owners": {"unit/Heavy": {}}}))

            db = root / "cards.sqlite"
            summary = scc.build_index(staging, meta, db, overlay_files=[thin_file])
            self.assertEqual(summary["total_cards"], 2)
            self.assertEqual(summary["overlay_decls"], 1)

            hits = scc.query_index(db, "single qubit Pauli twirl matrix", limit=5)
            self.assertEqual(hits[0]["fqn"], "Qatlib.Foundations.Thin.pauli_twirl")
            self.assertTrue(hits[0]["is_thin"])
            self.assertEqual(hits[0]["weights"]["Q"], 0)
            self.assertIn("Fin 2", hits[0]["carriers"])
            self.assertEqual(hits[1]["fqn"], "Qatlib.Concepts.Heavy.pauli_twirl_consumer")
            self.assertTrue(hits[1]["is_bundle"])

            # Filter max-q removes heavy consumer
            thin_only = scc.query_index(db, "Pauli twirl", limit=5, max_q=5)
            self.assertEqual([h["fqn"] for h in thin_only], ["Qatlib.Foundations.Thin.pauli_twirl"])


if __name__ == "__main__":
    unittest.main()
