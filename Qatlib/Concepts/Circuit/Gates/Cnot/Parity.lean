/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Gates.Cnot.WordExecution
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Transvection

@[expose] public section

/-!
# Binary parity of a CNOT word

Labels are columns over the two-element ring. Multiplying from the left adds the
control row to the target row. This label action is distinct from the complex
linear action on quantum amplitudes.
-/

open scoped Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitLang.QueryWords

namespace Qatlib.Concepts.CircuitLang.Gates.Cnot

variable {n : ℕ}

/-- Interpret a Boolean wire as a residue modulo two. -/
def bit (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Reading the residue as a bit recovers either Boolean value. -/
theorem bit_round_trip (b : Bool) : decide (bit b = 1) = b := by
  cases b <;> decide

/-- The two-element residue ring has no labels beyond the two Boolean values. -/
theorem residue_round_trip (b : ZMod 2) : bit (decide (b = 1)) = b := by
  revert b
  decide

/-- XOR is addition on binary column labels. -/
theorem bit_xor (a b : Bool) : bit (a ^^ b) = bit a + bit b := by
  cases a <;> cases b <;> decide

/-- The last instruction acts on the left of the column. -/
def parity (w : Word n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  (w.reverse.map fun p => Matrix.transvection p.2 p.1 (1 : ZMod 2)).prod

/-- Sequential parity maps compose in the same order as the complex denotations. -/
theorem parity_append (u v : Word n) : parity (u ++ v) = parity v * parity u := by
  simp [parity, List.reverse_append]

/-- A single row addition realizes one register update. -/
theorem parity_single (p : Fin n × Fin n) (x : Reg n) :
    parity [p] *ᵥ (bit ∘ x) = bit ∘ Function.update x p.2 (x p.2 ^^ x p.1) := by
  simp only [parity, List.reverse_singleton, List.map_cons, List.map_nil, List.prod_singleton,
    Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec, one_mul]
  funext i
  by_cases hi : i = p.2
  · subst i
    simp [bit_xor]
  · simp [hi]

/-- The register fold intertwines Boolean update and binary column multiplication. -/
theorem parity_action (w : Word n) (x : Reg n) :
    parity w *ᵥ (bit ∘ x) = bit ∘ act w x := by
  induction w generalizing x with
  | nil => simp [parity, act]
  | cons p w ih =>
    rw [show p :: w = [p] ++ w from rfl, parity_append, ← Matrix.mulVec_mulVec, parity_single]
    exact ih _

/-- Recover the output label from the binary matrix without changing the wire order. -/
theorem run_parity (w : Word n) (hw : Legal w) (x : Reg n) :
    Run 1 (program w) (Ket x) =
      Ket (fun i => decide ((parity w *ᵥ (bit ∘ x)) i = 1)) := by
  rw [run_basis w hw, parity_action]
  simp only [Function.comp_apply, bit_round_trip]

/-- Equal parity matrices imply equal operators, with legality on both sides. -/
theorem denote_eq_of_parity_eq (u v : Word n) (hu : Legal u) (hv : Legal v)
    (h : parity u = parity v) : Denote 1 (program u) = Denote 1 (program v) := by
  apply denote_eq_of_fold_eq u v hu hv
  intro x
  have e : bit ∘ act u x = bit ∘ act v x := by
    rw [← parity_action, ← parity_action, h]
  funext i
  simpa only [Function.comp_apply, bit_round_trip] using
    congrArg (fun y : Fin n → ZMod 2 => decide (y i = 1)) e

end Qatlib.Concepts.CircuitLang.Gates.Cnot
