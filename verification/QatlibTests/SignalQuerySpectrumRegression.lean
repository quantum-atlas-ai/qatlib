/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SignalJing26.MultivarQSP.QuerySpectrum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Matrix query degree regression

Two-dimensional words exercise the half-angle bound and the two directional bounds
on monomials with nonzero frequency in two different signal variables.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.SignalJing26.MultivarQSP.Sources
open Qatlib.Papers.SignalJing26

private def frequency (second : ℤ) (j : Fin 2) : ℤ := if j = 0 then 1 else second

private noncomputable def monomial (second : ℤ) : TrigPoly 2 :=
  Finsupp.single (frequency second) 1

private def rzWord : List (PhaseGate 2 Bool) :=
  [.query 0 .rz id, .query 1 .rz id]

private def controlledWord : List (PhaseGate 2 Bool) :=
  [.query 0 .forward id, .query 1 .inverse Bool.not]

/-- The concrete polynomial evaluates to its single two-variable character. -/
private theorem monomial_eval (second : ℤ) (x : Fin 2 → ℝ) :
    evalLaurent (monomial second) x =
      Complex.exp (Complex.I * ((x 0 : ℂ) + (second : ℂ) * (x 1 : ℂ))) := by
  unfold evalLaurent monomial
  rw [Finsupp.sum_single_index (by simp)]
  simp [frequency, Fin.sum_univ_two]

/-- The two signed controlled phases evaluate to the monomial of frequency `(1,-1)`. -/
private theorem controlled_entry (x : Fin 2 → ℝ) :
    evalLaurent (monomial (-1)) x = evalWord controlledWord x true true := by
  rw [monomial_eval]
  simp [evalWord, controlledWord, PhaseGate.eval, QueryKind.exponent, mul_add, Complex.exp_add]

/-- The two half-angle rotations evaluate to the monomial of frequency `(1,1)`. -/
private theorem rz_entry (x : Fin 2 → ℝ) :
    (monomial 1).eval x = evalWord rzWord (fun j => x j / 2) true true := by
  have hangle : (fun j => (2 : ℝ) * (x j / 2)) = x := by
    funext j
    ring
  calc
    (monomial 1).eval x = evalLaurent (monomial 1) (fun j => x j / 2) := by
      rw [eval_laurent_eq_eval_double, hangle]
    _ = evalWord rzWord (fun j => x j / 2) true true := by
      rw [monomial_eval]
      simp [evalWord, rzWord, PhaseGate.eval, QueryKind.exponent, mul_add, Complex.exp_add]

example : (∀ j, (monomial 1).degree j ≤ 1) ∧ (monomial 1).Parity (fun _ => 1) := by
  have h := rz_query_degree_and_parity rzWord true true (monomial 1)
    (fun j => by simp [rzWord, queryCount]) (fun j => by simp [rzWord, queryCount]) rz_entry
  have hcount : ∀ j, queryCount rzWord j .rz = 1 := by intro j; fin_cases j <;> decide
  simpa only [hcount, Nat.cast_one] using h

example : directionalDegree (monomial (-1)) 0 false = 1 ∧
    directionalDegree (monomial (-1)) 1 true = 1 := by
  have hrz : ∀ j, queryCount controlledWord j .rz = 0 := by intro j; simp [controlledWord, queryCount]
  have hf := (controlled_query_directional_degrees controlledWord true true _ hrz controlled_entry 0).1
  have hi := (controlled_query_directional_degrees controlledWord true true _ hrz controlled_entry 1).2
  exact ⟨le_antisymm hf (by simp [directionalDegree, monomial, frequency]),
    le_antisymm hi (by simp [directionalDegree, monomial, frequency])⟩

example : -(1 : ℤ) ≤ frequency (-1) 1 := by
  have hmem : frequency (-1) ∈ (monomial (-1)).support := by simp [monomial]
  exact (support_of_phase_word controlledWord true true _ controlled_entry hmem 1).1

example (P : TrigPoly 2) (h : ∀ x, evalLaurent P x = evalWord controlledWord x true true) :
    P = monomial (-1) :=
  eval_laurent_injective (funext fun x => (h x).trans (controlled_entry x).symm)

#print axioms eval_laurent_injective
#print axioms eval_laurent_eq_eval_double
#print axioms support_of_phase_word
#print axioms rz_query_degree_and_parity
#print axioms controlled_query_directional_degrees
