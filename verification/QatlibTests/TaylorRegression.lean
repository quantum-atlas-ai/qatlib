/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.UnbiasedBases.T0Neighborhood.TaylorHelpers
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section


/-!
# Regression Checks for the Unit-Interval Taylor Bound

Consumes the first-order Taylor bound on the unit interval with an arbitrary Banach-space target: functions with bounded second derivative satisfy the sharp constant one half, and a matrix-valued quadratic attains the bound exactly.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.TaylorRegression

open Set
open Qatlib.Concepts.UnbiasedBases.T0Neighborhood.Calculus
open scoped Matrix.Norms.L2Operator

-- The complete literal contract retains closed endpoints and arbitrary Banach
-- output, without a MUB frame or a conclusion supplied as an assumption.
example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f v a : ℝ → E) (M : ℝ)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (a t) t)
    (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖a t‖ ≤ M) :
    ‖f 1 - f 0 - v 0‖ ≤ M / 2 :=
  Qatlib.Concepts.UnbiasedBases.T0Neighborhood.Calculus.unit_interval_taylor_bound f v a M hf hv ha hb

-- A genuine matrix-valued quadratic saturates the factor one half.
-- This includes zero-dimensional matrices and the zero matrix.
example (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖(1 : ℝ) ^ 2 • A - (0 : ℝ) ^ 2 • A - (2 * (0 : ℝ)) • A‖ ≤
      (2 * ‖A‖) / 2 := by
  apply Qatlib.Concepts.UnbiasedBases.T0Neighborhood.Calculus.unit_interval_taylor_bound
    (fun t : ℝ => t ^ 2 • A) (fun t : ℝ => (2 * t) • A)
    (fun _ : ℝ => (2 : ℝ) • A) (2 * ‖A‖)
  · intro t _
    simpa using (hasDerivAt_pow 2 t).smul_const A
  · intro t _
    simpa using ((hasDerivAt_id t).const_mul 2).smul_const A
  · exact continuous_const.continuousOn
  · intro _ _
    simp [norm_smul]

example :
    ‖(1 : ℝ) ^ 2 - (0 : ℝ) ^ 2 - 2 * (0 : ℝ)‖ = (2 : ℝ) / 2 := by
  norm_num

end QatlibTests.TaylorRegression
