/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAlgorithms97.MainResults.DeutschJozsa

/-! A consumer example for #459/#460. Counts refer to query words, not a compiled
finite elementary gate set. This adds regression evidence without raising claim ranks. -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Papers.QAlgorithms97.MainResults.DeutschJozsa

namespace QatlibTests.ToolkitBootstrap

/-- The actual Deutsch-Jozsa word has one oracle query and two matrix macro gates. -/
theorem query_and_macro_counts (n : ℕ) :
    QueryCount (djCircuit n) = 1 ∧ GateCount (djCircuit n) = 2 ∧ Size (djCircuit n) = 3 := by
  simp [djCircuit, Size]

/-- Repeating the word counts queries and matrix macro gates syntactically. -/
theorem repeated_counts (n k : ℕ) :
    QueryCount (RepeatCircuit (djCircuit n) k) = k ∧
    GateCount (RepeatCircuit (djCircuit n) k) = 2 * k := by
  simp [queryCount_repeatCircuit, gateCount_repeatCircuit, djCircuit, Nat.mul_comm]

/-- An appended suffix executes on the concrete output of the oracle circuit. -/
theorem suffix_run {n : ℕ} (f : Reg n → Bool) (suffix : Circuit (Reg n × Bool)) :
    Run (BitOracleOn f) (djCircuit n ++ suffix) (TensorState (Ket (ZeroStr n)) Minus) =
      Run (BitOracleOn f) suffix (TensorState (djFinalState f) Minus) := by
  rw [run_append, (dj_circuit_run f).1]

/-- The all-false function is a satisfiable constant promise. -/
theorem constant_example :
    MeasureProb (djFinalState (fun _ : Reg 1 => false)) ({ZeroStr 1} : Finset (Reg 1)) = 1 := by
  exact dj_constant_zero_prob _ false (fun _ => rfl)

/-- A coordinate function on one bit is a satisfiable balanced promise. -/
theorem balanced_example :
    MeasureProb (djFinalState (fun x : Reg 1 => x 0)) ({ZeroStr 1} : Finset (Reg 1)) = 0 := by
  apply dj_balanced_zero_prob
  rw [djBalanced_iff_counts]
  decide

end QatlibTests.ToolkitBootstrap
