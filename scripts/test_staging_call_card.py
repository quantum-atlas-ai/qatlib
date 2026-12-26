#!/usr/bin/env python3
"""Unit tests for the unified 7-field Call Card + Scoped retriever."""
from __future__ import annotations

import contextlib
import gzip
import io
import json
from pathlib import Path
import sqlite3
import subprocess
import tempfile
import unittest
from unittest import mock

import staging_call_card as scc


class TestStagingCallCard(unittest.TestCase):
    def test_program_note_triggers_in_both_languages(self):
        match = scc.SCOPED_TRIGGERS["ProgramKit"].search
        for query in ("inverse access increases error", "INVERSE-QUERIES", "bidirectional",
                      "制备及其伴随", "估计正逆制备次数", "双向查询", "查询次数与总变差", "总变差 查询"):
            with self.subTest(query=query):
                self.assertIsNotNone(match(query))
        for query in ("inverse function", "inverse square root", "总变差距离", "分布查询", "正逆命题"):
            with self.subTest(query=query):
                self.assertIsNone(match(query))

    def test_copy_measurement_note_context(self):
        match = scc.SCOPED_TRIGGERS["ProgramKit"].search
        for query in ("POVMs on an input state", "adaptive measurement", "adaptive-measurements",
                      "stopping time cost", "event by a deadline in copies", "disjoint blocks of copies",
                      "copy register", "state copies", "stopping rule", "fresh copies", "副本开销",
                      "自适应测量", "测量结果的编号", "测量如何拉回", "使用副本的测量", "停机后消耗的副本数",
                      "副本数决定的代价", "测量结果重编号", "根据测量结果选择副本"):
            with self.subTest(query=query):
                self.assertIsNotNone(match(query))
        for query in ("copy a file", "copyright", "an adaptive series", "stopping criterion",
                      "random measurement error", "备份副本", "复制寄存器", "停机问题", "期望时间"):
            with self.subTest(query=query):
                self.assertIsNone(match(query))

    def test_copy_notes_gate_application_vocabulary(self):
        notes, gated = scc.load_usage_notes(scc.DEFAULT_NOTES_DIR)
        for suffix, intent in (("Program.povm_weight", "decoded"),
                               ("CopyPOVM.weight_batch", "disjoint"),
                               ("CopyPOVM.weight_adaptive", "variable"),
                               ("StoppingPOVM.by_time", "deadline"),
                               ("StoppingPOVM.charge", "tariff")):
            with self.subTest(suffix=suffix):
                name = "Qatlib.Concepts.ProgramKit." + suffix
                self.assertTrue(notes[name][1])
                _, postings = scc.card_postings(1, name, "", "", "", notes, gated)
                self.assertIn((intent, 1, 3.6, "ProgramKit"), postings)

    def test_program_and_concentration_module_notes_and_triggers(self):
        notes, gated = scc.load_usage_notes(scc.DEFAULT_NOTES_DIR)
        checks = (
            ("Qatlib.Concepts.ProgramKit.PortWord.bill_compile", "ProgramKit", "substitution"),
            ("Qatlib.Concepts.ProgramKit.PortWord.matrix_multiplex", "ProgramKit", "coherent"),
            ("Qatlib.Concepts.AmplitudeCore.CountedPower.quarter_amplify", "AmplitudeCore", "uniform"),
            ("Qatlib.Concepts.MixedFidelity.FidelityMetric.conditional_trace_of_scaled_error", "MixedFidelity", "postselection"),
            ("Qatlib.Concepts.MonteCarloMean.FinDistBounds.all_medians_confidence", "MonteCarloMean", "median"),
            ("Qatlib.Concepts.MonteCarloMean.FinDistBounds.bounded_trace_step", "MonteCarloMean", "martingale"),
            ("Qatlib.Concepts.ClusterPatterns.ClusterCompile.mbqcCnot_matrix", "ClusterPatterns", "conjugate"),
        )
        for fqn, dom, tok in checks:
            with self.subTest(fqn=fqn):
                self.assertIn(fqn, notes)
                _, postings = scc.card_postings(1, fqn, "", "", "", notes, gated)
                self.assertTrue(any(p[0] == tok and p[3] == dom for p in postings), f"missing {(tok, dom)} in {postings}")

    def test_lean_consumer_uses_names_only_and_checks_owners(self):
        a = {"module": "Qatlib.Concepts.Demo", "fqn": "N.first", "type": "#eval invalid",
             "note": "anything", "scope_note": "untrusted"}
        b = {**a, "fqn": "N.step?_exists"}
        source = scc.lean_check_source([a, b])
        self.assertEqual(source.count("import Qatlib.Concepts.Demo\n"), 1)
        self.assertIn("#check @N.first", source)
        self.assertIn("#check @N.step?_exists", source)
        self.assertIn('("Qatlib.Concepts.Demo", "N.first")', source)
        self.assertIn("getModuleIdxFor?", source)
        self.assertIn("collectAxioms", source)
        for junk in ("#eval invalid", "anything", "untrusted"):
            self.assertNotIn(junk, source)
        with self.assertRaises(ValueError):
            scc.lean_check_source([])
        for value in ("A\n#eval invalid", "A B", "a/b", "A..b", "A.0", "--", "«foo»", ""):
            for key in ("module", "fqn"):
                with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                    scc.lean_check_source([{**a, key: value}])

    def test_query_can_emit_a_fresh_consumer_without_altering_json(self):
        hit = {"module": "Qatlib.Demo", "fqn": "Qatlib.first"}
        with tempfile.TemporaryDirectory() as td, mock.patch.object(scc, "query_index", return_value=[hit]):
            path = Path(td) / "Check.lean"
            args = ["query", "--db", "dummy", "--json", "--lean-check", str(path), "sample"]
            log = io.StringIO()
            with contextlib.redirect_stdout(log):
                self.assertEqual(scc.main(args), 0)
            self.assertEqual(json.loads(log.getvalue()), [hit])
            self.assertIn("#check @Qatlib.first", path.read_text())
            path.write_text("keep this", encoding="utf-8")
            with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
                scc.main(args)
            self.assertEqual(path.read_text(), "keep this")

    def test_detect_carriers_preconditions_and_bundle_flags(self):
        self.assertIn("Fin 2", scc.detect_carriers("Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ"))
        self.assertIn("Bool", scc.detect_carriers("Matrix Bool Bool ℂ"))
        self.assertIn("ZMod 2", scc.detect_carriers("Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ"))
        self.assertIn("Polymorphic Matrix", scc.detect_carriers("Matrix (A × B) (A × B) ℂ → Matrix B B ℂ"))
        self.assertIn("Ring-polymorphic", scc.detect_carriers("{R : Type*} [Ring R] → Matrix (Fin 2) (Fin 2) R"))
        self.assertTrue(scc.is_bundle_decl("Qatlib.Concepts.FiniteLocc.LOCCProgram.g3", "A ∧ B"))
        self.assertTrue(scc.is_bundle_decl("Qatlib.Concepts.Foo.bar_consumer", "True"))
        self.assertFalse(scc.is_bundle_decl("Qatlib.Foundations.Pauli.pauli_twirl", "A = B"))
        pre = scc.detect_preconditions(
            "IsIsometry J → U ∈ Matrix.unitaryGroup I ℂ → ρ.PosSemidef → Matrix.trace ρ = 1 → True"
        )
        self.assertIn("Isometry", pre)
        self.assertIn("Unitary", pre)
        self.assertIn("PosSemidef / PSD", pre)
        self.assertIn("DensityOperator / Tr=1", pre)

    def test_let_in_type_not_truncated(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            f = root / "Qatlib" / "Foundations" / "Rot.lean"
            f.parent.mkdir(parents=True)
            f.write_text(
                "module\n"
                "namespace Qatlib.Foundations.Rot\n"
                "/-- Parameter shift with let in type. -/\n"
                "theorem involRot_circuit_entry_paramShift (G : Matrix (Fin 2) (Fin 2) ℂ) (hG : Gᴴ = G) (θ : ℝ) :\n"
                "    let f : ℝ → ℝ := fun t =>\n"
                "      (G 0 0).re\n"
                "    HasDerivAt f ((1 / 2 : ℝ) * (f (θ + Real.pi / 2) - f (θ - Real.pi / 2))) θ := by\n"
                "  sorry\n"
                "end Qatlib.Foundations.Rot\n",
                encoding="utf-8",
            )
            decls = scc.parse_lean_file_decls(f, root)
            self.assertEqual(len(decls), 1)
            sig = decls[0]["type"]
            self.assertIn("let f : ℝ → ℝ := fun t =>", sig)
            self.assertIn("HasDerivAt f ((1 / 2 : ℝ) * (f (θ + Real.pi / 2) - f (θ - Real.pi / 2))) θ", sig)

    def test_incremental_overlay_pin_guard_errata_and_ranking(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            staging = root / "staging"
            meta = root / "meta"
            (staging / "Qatlib" / "Foundations" / "Thin").mkdir(parents=True)
            (staging / "Qatlib" / "Concepts" / "Heavy").mkdir(parents=True)

            thin_file = staging / "Qatlib" / "Foundations" / "Thin" / "Pauli.lean"
            thin_file.write_text(
                "module\n"
                "public import Mathlib.LinearAlgebra.Matrix.Trace\n"
                "namespace Qatlib.Foundations.Thin\n"
                "/-- Exact single-qubit Pauli twirl identity on 2x2 matrices. -/\n"
                "theorem pauli_twirl (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian) : A = A := by rfl\n"
                "end Qatlib.Foundations.Thin\n",
                encoding="utf-8",
            )

            heavy_file = staging / "Qatlib" / "Concepts" / "Heavy" / "Big.lean"
            heavy_file.write_text(
                "module\npublic import Qatlib.Foundations.Thin.Pauli\n"
                + "".join(f"public import Qatlib.Concepts.Dep{i}\n" for i in range(60)),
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
            (oi / "index.json").write_text(json.dumps({"code": "aaaa1111", "owners": {"unit/Heavy": {}}}))

            # Add paper errata linked to heavy consumer
            (meta / "metadata" / "papers").mkdir(parents=True)
            (meta / "metadata" / "papers" / "DemoPaper26.json").write_text(
                json.dumps({
                    "id": "DemoPaper26",
                    "literature_errata": [
                        {
                            "id": "e001",
                            "classification": "boundary",
                            "source": {"locator": "Lemma 4"},
                            "summary": "Requires chi = 1.",
                            "lean_evidence": [{"fqn": "Qatlib.Concepts.Heavy.pauli_twirl_consumer"}],
                        }
                    ],
                }),
                encoding="utf-8",
            )

            db = root / "cards.sqlite"
            # Strict pin mismatch must fail closed
            with self.assertRaises(ValueError):
                scc.build_index(
                    staging, meta, db,
                    expected_commit="bbbb2222", strict_pin=True, notes_dir=root / "no_notes",
                )

            summary = scc.build_index(
                staging, meta, db,
                expected_commit="aaaa1111", strict_pin=True,
                overlay_files=[thin_file], notes_dir=root / "no_notes",
            )
            self.assertEqual(summary["total_cards"], 2)
            self.assertEqual(summary["overlay_decls"], 1)
            self.assertEqual(summary["errata_linked_cards"], 1)

            hits = scc.query_index(db, "single qubit Pauli twirl matrix", limit=5)
            self.assertEqual(hits[0]["fqn"], "Qatlib.Foundations.Thin.pauli_twirl")
            self.assertTrue(hits[0]["is_thin"])
            self.assertEqual(hits[0]["open_hint"], "Qatlib.Foundations.Thin")
            self.assertIn("Hermitian", hits[0]["preconditions"])
            self.assertEqual(hits[1]["fqn"], "Qatlib.Concepts.Heavy.pauli_twirl_consumer")
            self.assertTrue(hits[1]["is_bundle"])
            self.assertEqual(len(hits[1]["errata"]), 1)
            rendered = scc.format_call_card(hits[1])
            self.assertIn("DemoPaper26:e001", rendered)

            thin_only = scc.query_index(db, "Pauli twirl", limit=5, max_q=5)
            self.assertEqual([h["fqn"] for h in thin_only], ["Qatlib.Foundations.Thin.pauli_twirl"])

            # A changed leaf affects unchanged metadata importers. Preserve
            # their compiled types and postings while updating all weights.
            thin_file.write_text(thin_file.read_text().replace(
                "module\n", "module\npublic import Physlib.B\npublic import Qatlib.Foundations.More\n"))
            delta = scc.update_overlay(staging, db, overlay_files=[thin_file])
            self.assertEqual(delta["reweighted_modules"], 1)
            with sqlite3.connect(db) as con:
                self.assertEqual(con.execute(
                    "SELECT q, m, p, is_thin, source, type FROM cards WHERE module='Qatlib.Concepts.Heavy.Big'"
                ).fetchone(), (62, 1, 1, 0, "metadata", unit_payload["declarations"][0]["type"]))
            self.assertEqual(len(scc.query_index(db, "pauli twirl")[1]["errata"]), 1)

    def test_incremental_move_retains_notes_and_errata(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            staging = root / "staging"
            old = staging / "Qatlib" / "Concepts" / "Grover.lean"
            new = old.with_name("CountedEvent.lean")
            old.parent.mkdir(parents=True)
            fqn = "Qatlib.Concepts.AmplitudeCore.event_spec"
            old.write_text("module\nnamespace Qatlib.Concepts.AmplitudeCore\n"
                           "theorem event_spec : True := by trivial\n"
                           "end Qatlib.Concepts.AmplitudeCore\n")
            git = ["git", "-C", str(staging)]
            subprocess.run([*git, "init", "-q"], check=True)
            subprocess.run([*git, "add", "."], check=True)
            subprocess.run([*git, "-c", "user.email=test@example.com", "-c", "user.name=Test",
                            "-c", "commit.gpgsign=false", "commit", "-qm", "base"], check=True)
            meta = root / "metadata"
            oi = meta / "object-index"
            (oi / "unit").mkdir(parents=True)
            (oi / "index.json").write_text(json.dumps({"code": "test", "owners": {"unit/Grover": {}}}))
            (oi / "unit" / "Grover.json.gz").write_bytes(gzip.compress(json.dumps({
                "declarations": [{"fqn": fqn, "module": "Qatlib.Concepts.Grover",
                                  "kind": "theorem", "type": "True"}],
            }).encode()))
            papers = meta / "metadata" / "papers"
            papers.mkdir(parents=True)
            (papers / "demo.json").write_text(json.dumps({
                "id": "demo", "errata": [{"id": "e001", "claims": ["c001"], "summary": "Endpoint"}],
                "theorem_bindings": [{"fqn": fqn, "claims": ["c001"]}],
            }))
            notes = root / "notes"
            notes.mkdir()
            (notes / "wave-uses.txt").write_text(f"{fqn}|angularreadout|Custom endpoint note.\n")
            db = root / "index.db"
            scc.build_index(staging, meta, db, notes_dir=notes)

            def rows():
                with sqlite3.connect(db) as con:
                    return con.execute(
                        "SELECT fqn, module, scope_note, errata FROM cards ORDER BY fqn"
                    ).fetchall()

            # A note-only edit applies to an untouched compiled card as well.
            (notes / "wave-uses.txt").write_text(f"{fqn}|newhint|Revised note.\n")
            scc.update_overlay(staging, db, notes_dir=notes)
            self.assertEqual(scc.query_index(db, "amplitude newhint")[0]["scope_note"], "Revised note.")
            self.assertEqual(scc.query_index(db, "angularreadout"), [])
            (notes / "wave-uses.txt").write_text(f"{fqn}|angularreadout|Custom endpoint note.\n")
            scc.update_overlay(staging, db, notes_dir=notes)

            # Simulate an older DB without the independent errata mapping.
            with sqlite3.connect(db) as con:
                con.execute("DELETE FROM meta WHERE key = 'errata_by_fqn'")
            old.rename(new)
            subprocess.run([*git, "add", "-A"], check=True)
            before = rows()
            with mock.patch.object(scc, "parse_lean_file_decls", side_effect=ValueError("bad delta")):
                with self.assertRaisesRegex(ValueError, "bad delta"):
                    scc.update_overlay(staging, db)
            self.assertEqual(rows(), before)
            with self.assertRaisesRegex(ValueError, "Cannot inspect"):
                scc.update_overlay(staging, db, base_ref="missing-revision")
            self.assertEqual(rows(), before)
            for _ in range(2):
                update = scc.update_overlay(staging, db)
                self.assertEqual(update["overlay_decls"], 1)
                self.assertEqual(rows(), [(fqn, "Qatlib.Concepts.CountedEvent", *before[0][2:])])
                hits = scc.query_index(db, "amplitude angularreadout")
                self.assertEqual(hits[0]["scope_note"], "Custom endpoint note.")
                self.assertEqual(hits[0]["errata"][0]["id"], "e001")
                self.assertEqual(scc.query_index(db, "angularreadout"), [])
                with sqlite3.connect(db) as con:
                    summary = json.loads(con.execute("SELECT value FROM meta WHERE key='summary'").fetchone()[0])
                    self.assertEqual(summary["total_cards"], 1)
                    self.assertEqual(summary["overlay_decls"], 1)
                    self.assertEqual(summary["errata_linked_cards"], 1)
                    self.assertEqual(summary["object_index_code"], "test")
                    self.assertEqual(con.execute("SELECT count(*) FROM note_postings").fetchone()[0], 1)

            new.unlink()
            scc.update_overlay(staging, db)
            self.assertEqual(rows(), [])
            with sqlite3.connect(db) as con:
                self.assertEqual(con.execute("SELECT count(*) FROM postings").fetchone()[0], 0)
                self.assertEqual(con.execute("SELECT count(*) FROM note_postings").fetchone()[0], 0)


if __name__ == "__main__":
    unittest.main()
