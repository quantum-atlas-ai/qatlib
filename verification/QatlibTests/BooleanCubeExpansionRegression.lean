/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.BooleanFourier.CubeExpansion.DiscreteDerivative
import Mathlib.Tactic.NormNum

/-!
# Ordinary-module consumers of finite sign-cube Fourier analysis

The witnesses have two coordinates. They exercise a nonzero interaction coefficient, cancellation
under a genuine mixture, and a Boolean conjunction with a nonconstant derivative.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.BooleanCubeExpansionRegression

open Qatlib.Foundations.BooleanFourier.CubeExpansion
open scoped BigOperators

private abbrev Cube := SignCube (Fin 2)

/-- The parity monomial uses both coordinates. -/
private noncomputable def parityCoefficients (s : Finset (Fin 2)) : ℝ :=
  if s = Finset.univ then 1 else 0

/-- The full two-coordinate Fourier coefficient of the parity polynomial is exactly one. -/
example : coefficient (evaluate parityCoefficients) Finset.univ = 1 := by
  simp [parityCoefficients]

/-- The parity function has a unique multilinear expansion. -/
example : ∃! a : Finset (Fin 2) → ℝ, ∀ x : Cube, evaluate a x = evaluate parityCoefficients x :=
  existsUnique_expansion _

/-- The normalized mean square of parity is one by coefficient Parseval. -/
example : uniformMean (fun x : Cube => evaluate parityCoefficients x ^ 2) = 1 := by
  rw [parseval]
  simp [parityCoefficients, ite_pow]

/-- The two members share a nonzero mean and have opposite interaction coefficients. -/
private noncomputable def predicates (b : Bool) : Cube → ℝ :=
  evaluate (fun s => if s = ∅ then 2 else if s = Finset.univ then boolSign b else 0)

/-- The equally weighted family is pointwise centered, although it has a nonzero coefficient
in the positive member. -/
example : (∀ x : Cube, ∑ b : Bool, (1 / 2 : ℝ) * (predicates b x - uniformMean (predicates b)) = 0)
    ∧ coefficient (predicates true) Finset.univ = 1 := by
  have huniv : (Finset.univ : Finset (Fin 2)) ≠ ∅ := by decide
  constructor
  · apply (weighted_centered_eq_zero_iff _ predicates).2
    intro s hs
    by_cases h : s = Finset.univ
    · subst s
      norm_num [predicates, huniv, Fintype.sum_bool, boolSign]
    · norm_num [predicates, hs, h, Fintype.sum_bool]
  · norm_num [predicates, huniv, boolSign]

/-- Put value one at the all-positive vertex and zero at the other vertices. -/
private noncomputable def conjunction (x : Cube) : ℝ :=
  if x 0 && x 1 then 1 else 0

/-- The conjunction realizes the nonconstant-derivative hypothesis, yielding a positive bound
without any assumption on the Fourier coefficients. -/
example : (1 / 16 : ℝ) ≤ uniformVariance (discreteDerivative conjunction 0) := by
  have hvals (x : Cube) : conjunction x = 0 ∨ conjunction x = 1 := by
    unfold conjunction
    split <;> simp
  have hne : ∃ x y, discreteDerivative conjunction 0 x ≠ discreteDerivative conjunction 0 y := by
    refine ⟨fun _ => true, fun _ => false, ?_⟩
    norm_num [discreteDerivative, conjunction, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  calc
    (1 / 16 : ℝ) = (1 / 4) / 2 ^ Fintype.card (Fin 2) := by norm_num
    _ ≤ _ := discreteDerivative_variance_ge conjunction hvals 0 hne

/-- Differentiation removes the first variable from the nonzero parity interaction. -/
example (x : Cube) :
    discreteDerivative (evaluate parityCoefficients) 0 x = boolSign (x 1) := by
  rw [discreteDerivative_eq_sum]
  have hs : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have hterm (s : Finset (Fin 2)) :
      (if (0 : Fin 2) ∈ s then parityCoefficients s * character (s.erase 0) x else 0) =
        if s = Finset.univ then boolSign (x 1) else 0 := by
    by_cases h : s = Finset.univ
    · simp [h, parityCoefficients, hs, character]
    · simp [h, parityCoefficients]
  simp [hterm]

end QatlibTests.BooleanCubeExpansionRegression
