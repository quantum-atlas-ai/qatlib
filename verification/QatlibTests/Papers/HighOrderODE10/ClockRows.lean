/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HighOrderODE10.ClockSystem.Encoding
public import Qatlib.Concepts.MultistepODE.MethodCert.Euler
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section


/-! # End-to-end finite clock regression with nonzero inhomogeneous forcing

A two-step method with asymmetric alpha and sum beta=3 gives startup RHS=2,
main RHS=6 and four constant tail copies. This distinguishes coefficient
orientation and the two forcing sectors. No stability certificate is assumed.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Matrix

namespace QatlibTests.Papers.HighOrderODE10.ClockRows
open Qatlib.Papers.HighOrderODE10.MainResults
open Qatlib.Concepts.MultistepODE.ClockSystem
open Qatlib.Papers.HighOrderODE10.ClockSystem.Encoding

/-- A real two-step input with deliberately asymmetric coefficients. -/
def method : SourceMultistepMethod := ⟨2, by decide, ![-2,1,1], ![1,1,1], 0⟩

/-- The actual affine history and its constant final-time padding. -/
def history (t : Fin 9) (_ : Fin 1) : ℂ := ![1,3,5,7,9,9,9,9,9] t

/-- Nonzero forcing gives genuinely different startup and main right-hand-side rows. -/
theorem rhsDistinct : sourceRhs method 8 1 (fun _ : Fin 1 => 1) (fun _ => 2) 1 0 = 2 ∧
    sourceRhs method 8 1 (fun _ : Fin 1 => 1) (fun _ => 2) 2 0 = 6 := by
  unfold sourceRhs method
  norm_num [rhs, Fin.sum_univ_succ]

/-- This history satisfies the actual scalar-space recurrence at every clock time. -/
theorem recurrence : Recurs method.k (fun ell => (method.alpha ell : ℂ))
    (fun ell => (method.beta ell : ℂ)) 1 (0 : Matrix (Fin 1) (Fin 1) ℂ)
    (fun _ => 1) (fun _ => 2) history := by
  unfold Recurs method
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i; fin_cases i; norm_num [history]
  · intro t hz ht
    funext i
    fin_cases t <;> fin_cases i <;>
      norm_num [method, history, previous, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at *
  · intro t ht hL
    funext i
    fin_cases t <;> fin_cases i <;>
      norm_num [history, termTime, method, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at *
  · intro t ht
    funext i
    fin_cases t <;> fin_cases i <;>
      norm_num [history, previous] at *

/-- The actual flattened finite matrix, not a residual proxy, solves the supplied RHS. -/
theorem matrixSolution : sourceMatrix method 8 1 (0 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ
    flatVec history = flatVec (sourceRhs method 8 1 (fun _ => 1) (fun _ => 2)) :=
  (equations27_28 method (by decide) 1 0 (fun _ => 1) (fun _ => 2) history).mpr recurrence

/-- The farthest actual solution block is copied from the final-time block. -/
theorem copiedFinal : history 8 = history 4 :=
  finalCopies method (by decide) 1 0 (fun _ => 1) (fun _ => 2) history matrixSolution 8 (by decide)

end QatlibTests.Papers.HighOrderODE10.ClockRows
