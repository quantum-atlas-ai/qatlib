/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Search.Uniform

@[expose] public section

/-!
# Paying for every phase mark and validation with one Boolean oracle evaluation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Search

open Matrix Filter
open Real (sqrt)
open scoped ENNReal Topology
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.BHMTQSearch
open Qatlib.Papers.AmpEstBrass00.MainResults.SourceBounds
open Qatlib.Papers.QCounting98.MainResults.ActualCounting

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery

omit [Nonempty X] in
/-- The marked-set reflection is precisely the phase oracle of the input predicate. -/
theorem reflection_eq (F : X → Bool) : preparedMark (sourceMarked F) = PhaseOracle F := by
  simp only [preparedMark_eq_diagonal, PhaseOracle, sourceMarked,
    Finset.mem_filter, Finset.mem_univ, true_and]

omit [Nonempty X] in
/-- A search attempt with `k` ordinary iterates has a `k`-evaluation realization
preserving the law on every set of data labels, including singletons. -/
theorem measured_attempt (A : Matrix X X ℂ) (hA : A ∈ unitaryGroup X ℂ) (j : X)
    (F : X → Bool) (k : ℕ) :
    let C := preparedAACircuit A j k
    IsUnitaryCircuit (LiftCircuit C) ∧ QueryCount (LiftCircuit C) = k ∧
      ∀ T : Finset X, MeasureProb
          (Run (BitOracleOn F) (LiftCircuit C) (TensorState (Ket j) Minus))
          (T ×ˢ Finset.univ) =
        MeasureProb (Run (preparedMark (sourceMarked F)) C (Ket j)) T := by
  intro C
  have h := prepared_aa_actual_circuit A j (sourceMarked F) k hA
  exact ⟨h.1.lift, (queryCount_liftCircuit C).trans h.2.1, fun T => by
    rw [reflection_eq, measureProb_run_liftCircuit_bitOracleOn]⟩

omit [Nonempty X] in
/-- A measured candidate is verified with one fresh evaluation in a false answer bit. -/
theorem validation (F : X → Bool) (y : X) :
    Run (BitOracleOn F) [Step.query] (Ket (y, false)) = Ket (y, F y) ∧
      QueryCount ([Step.query] : Circuit (X × Bool)) = 1 := by
  rw [run_query_bitOracleOn_ket]
  simp

omit [Nonempty X] in
/-- The two paths in a search round have the evaluation counts recorded by its
second ledger. After the initial failed check there is a fresh depth-`k` trial. -/
theorem round_bill (A : Matrix X X ℂ) (hA : A ∈ unitaryGroup X ℂ) (j : X) (k : ℕ) :
    let direct := QueryCount (LiftCircuit (preparedAACircuit A j 0))
    let fallback := QueryCount (LiftCircuit (preparedAACircuit A j k))
    let check := QueryCount ([Step.query] : Circuit (X × Bool))
    direct + check = 1 ∧ direct + check + fallback + check = 2 + k := by
  dsimp only
  rw [queryCount_liftCircuit, queryCount_liftCircuit,
    (prepared_aa_actual_circuit A j ∅ 0 hA).2.1, (prepared_aa_actual_circuit A j ∅ k hA).2.1]
  simp
  omega

end Qatlib.Papers.QCounting98.MainResults.Search
