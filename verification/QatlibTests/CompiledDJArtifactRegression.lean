/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Qatlib.Foundations.PureStateMath.Qubit
public import Qatlib.Foundations.QueryWordCore.Circuit
public import Qatlib.Concepts.CostModels.Budget
public import Qatlib.Papers.QAlgorithms97.MainResults.DeutschJozsa
public import Qatlib.Concepts.GateArtifacts.Ledger
public import Qatlib.Concepts.GateArtifacts.CleanReset
public import Qatlib.Papers.QAlgorithms97.MainResults.CompiledOracle.DJArtifact

@[expose] public section

/-!
# Consumer regression for the compiled Deutsch–Jozsa artifact

An ordinary-module consumer of the compiled Deutsch–Jozsa artifact. It checks the constant
and XOR readouts on one address wire, checks the ledger of the two-wire chain against its
source budget, and verifies scratch reset and unknown elementary counts for the two-wire
AND oracle.
-/

namespace QatlibTests.CompiledDJArtifactRegression

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit (Run QueryCount)
open Qatlib.Concepts.CostModels.Budget (BudgetLe CompileCert certQueryBound)
open Qatlib.Concepts.GateArtifacts.Ledger
open Qatlib.Concepts.GateArtifacts.CleanReset
open Qatlib.Papers.QAlgorithms97.MainResults.CompiledOracle.DJArtifact
open Qatlib.Papers.QAlgorithms97.MainResults.DeutschJozsa
  (DJConstant DJBalanced djBalanced_iff_counts djCircuit deutschJozsa_single_query)

/-- The empty chain is the constant zero oracle. -/
theorem xorSel_nil_is_constant : DJConstant (xorSel ([] : List (Fin 1))) :=
  ⟨false, fun _ => rfl⟩

/-- The single-link chain on one address wire is balanced. -/
theorem xorSel_singleton_is_balanced : DJBalanced (xorSel [0] : Reg 1 → Bool) := by
  rw [djBalanced_iff_counts]
  have hcard : (Finset.univ.filter (fun x : Reg 1 => xorSel [0] x)).card = 1 := by decide
  rw [hcard, pow_one]

/-- One address wire, constant oracle: the compiled program returns the zero address with
certainty. -/
theorem one_wire_constant_readout (oracle : Matrix (DJReg 1) (DJReg 1) ℂ) :
    MeasureProb
      (Run oracle (toCircuit (DJReg 1) (DJGate.matrix 1) (djProgram 1 (chainBlock 1 [])))
        (djInit 1)) (addrEvent 1 {ZeroStr 1}) = 1 :=
  djProgram_constant 1 (chainBlock 1 []) (chainBlock_isClassical 1 []) (xorSel [])
    (chainBlock_spec 1 []) xorSel_nil_is_constant oracle

/-- One address wire, XOR oracle: the compiled program never returns the zero address and
returns a nonzero address with certainty. -/
theorem one_wire_balanced_readout (oracle : Matrix (DJReg 1) (DJReg 1) ℂ) :
    MeasureProb
      (Run oracle (toCircuit (DJReg 1) (DJGate.matrix 1) (djProgram 1 (chainBlock 1 [0])))
        (djInit 1)) (addrEvent 1 {ZeroStr 1}) = 0 ∧
    MeasureProb
      (Run oracle (toCircuit (DJReg 1) (DJGate.matrix 1) (djProgram 1 (chainBlock 1 [0])))
        (djInit 1)) (addrEvent 1 ((Finset.univ : Finset (Reg 1)).erase (ZeroStr 1))) = 1 :=
  djProgram_balanced 1 (chainBlock 1 [0]) (chainBlock_isClassical 1 [0]) (xorSel [0])
    (chainBlock_spec 1 [0]) xorSel_singleton_is_balanced oracle

/-- The direct chain flips the answer bit by the XOR of the two address bits on a concrete
basis state. -/
theorem chain_concrete :
    blockPerm 2 (chainBlock 2 [0, 1]) ((fun i => i.val == 1, false), (false, PUnit.unit)) =
      ((fun i => i.val == 1, true), (false, PUnit.unit)) := by
  decide

/-- The macro Deutsch–Jozsa word at two address wires makes one black-box query, while its
compiled chain artifact makes none: the query is replaced by two CNOT gates. -/
theorem macro_query_replaced_by_gates :
    QueryCount (djCircuit 2) = 1 ∧
    QueryCount (toCircuit (DJReg 2) (DJGate.matrix 2) (djProgram 2 (chainBlock 2 [0, 1]))) = 0 ∧
    (ledgerOf (chainArtifact 2 [0, 1])).twoQ = some 2 :=
  ⟨(deutschJozsa_single_query (fun _ => false)).2.2, queryCount_toCircuit _ _ _,
    (chain_ledger 2 [0, 1]).2.2.2.1⟩

/-- The ledger of the two-wire chain artifact: six one-qubit gates, two CNOTs, zero T-count,
depth five, and width three. -/
theorem two_wire_ledger :
    (ledgerOf (chainArtifact 2 [0, 1])).oneQ = some 6 ∧
    (ledgerOf (chainArtifact 2 [0, 1])).twoQ = some 2 ∧
    (ledgerOf (chainArtifact 2 [0, 1])).tCount = some 0 ∧
    (ledgerOf (chainArtifact 2 [0, 1])).depth = some 5 ∧
    (ledgerOf (chainArtifact 2 [0, 1])).width = some 3 := by
  obtain ⟨-, -, h1, h2, ht⟩ := chain_ledger 2 [0, 1]
  refine ⟨?_, h2, ht, ?_, ?_⟩
  · rw [h1]
  · simp only [ledgerOf, chain_depth_of_ne_nil 2 [0, 1] (by simp), List.length_cons,
    List.length_nil]
  · rw [chain_width 2 [0, 1]]

/-- The empty chain at two address wires has depth two: the two Hadamard layers overlap with
the answer preparation. -/
theorem two_wire_empty_chain_depth : depth (chainArtifact 2 []) = 2 := chain_depth_empty 2

/-- The two-wire chain ledger fits its source budget, and the public certificate yields the
measured zero-query bound read off the artifact. -/
theorem two_wire_cert :
    BudgetLe (ledgerOf (chainArtifact 2 [0, 1])) (chainBudget 2 [0, 1]) :=
  chain_cert 2 [0, 1] (by simp)

/-- The compilation certificate of the two-wire chain artifact. -/
def twoWireCert : CompileCert (fun q : Artifact (DJWire 2) => ledgerOf q) (chainBudget 2 [0, 1]) :=
  ⟨chainArtifact 2 [0, 1], chain_cert 2 [0, 1] (by simp)⟩

/-- The public certificate yields the measured zero-query bound read off the artifact. -/
theorem two_wire_cert_queries :
    ∃ a, (ledgerOf twoWireCert.out).queries = some a ∧ a ≤ 0 :=
  certQueryBound twoWireCert rfl

/-- The compute–copy–uncompute block realises the AND oracle at two address wires. -/
theorem and_block_two_wires (x : Reg 2) (b : Bool) :
    blockPerm 2 (andBlock 2 0 1) ((x, b), (false, PUnit.unit)) =
      ((x, b ^^ (x 0 && x 1)), (false, PUnit.unit)) :=
  andBlock_spec 2 0 1 x b

/-- The compiled AND program returns its scratch register to the reset value with certainty. -/
theorem and_program_scratch_clean (oracle : Matrix (DJReg 2) (DJReg 2) ℂ) :
    MeasureProb
      (Run oracle (toCircuit (DJReg 2) (DJGate.matrix 2) (djProgram 2 (andBlock 2 0 1)))
        (djInit 2))
      ((Finset.univ : Finset (Reg 2 × Bool)) ×ˢ
        ({(false, PUnit.unit)} : Finset (Bool × PUnit))) = 1 :=
  djProgram_scratch_clean 2 (andBlock 2 0 1) (andBlock_isClassical 2 0 1) (fun x => x 0 && x 1)
    (andBlock_spec 2 0 1) oracle

/-- A Toffoli occurrence keeps every elementary count of the compiled AND artifact unmodeled. -/
theorem and_counts_stay_unknown :
    (ledgerOf (artifact 2 (djProgram 2 (andBlock 2 0 1)))).oneQ = none ∧
    (ledgerOf (artifact 2 (djProgram 2 (andBlock 2 0 1)))).twoQ = none ∧
    (ledgerOf (artifact 2 (djProgram 2 (andBlock 2 0 1)))).tCount = none :=
  and_counts_unknown 2 0 1

/-- Depth is subadditive and width is subadditive over concatenation of the chain artifacts. -/
theorem chain_append_bounds (js ks : List (Fin 2)) :
    depth (chainArtifact 2 js ++ chainArtifact 2 ks) ≤
      depth (chainArtifact 2 js) + depth (chainArtifact 2 ks) ∧
    ((wiresOf (chainArtifact 2 js ++ chainArtifact 2 ks)).card ≤
      (wiresOf (chainArtifact 2 js)).card + (wiresOf (chainArtifact 2 ks)).card) :=
  ⟨depth_append_le _ _, card_wiresOf_append_le _ _⟩

end QatlibTests.CompiledDJArtifactRegression
