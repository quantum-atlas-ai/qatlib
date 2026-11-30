/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.NonlinearSDE26.StochSimulation.PathwiseEnergy
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.NormNum

/-!
# Nonzero quadratic and forcing terms in the zero-rate branch

The constant path at one solves the scalar equation with drift `x² - 2x` and
unit forcing. The energy bound uses a zero net growth rate and a positive
forcing contribution.
-/

set_option autoImplicit false
set_option warningAsError true

open Set
open Qatlib.Papers.NonlinearSDE26.StochSimulation

/-- The linear part of the scalar drift, multiplication by negative two. -/
private noncomputable def linearDrift : ℝ →L[ℝ] ℝ :=
  (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ

/-- The exact scalar solution has energy one and the zero-growth envelope is three halves. -/
example : (1 : ℝ) ≤ 3 / 2 := by
  let x : ℝ → ℝ := fun _ => 1
  let f : ℝ → ℝ := fun _ => 1
  have h := quadratic_path_energy_le x f linearDrift (ContinuousLinearMap.mul ℝ ℝ)
    1 (-2) 1 2 1 (by norm_num)
    (fun s _ => by
      convert hasDerivAt_const s (1 : ℝ) using 1
      norm_num [x, f, linearDrift])
    (fun _ _ => by norm_num [x, linearDrift, Real.inner_apply])
    (fun _ _ => by norm_num [x, Real.inner_apply])
    (fun _ _ => by norm_num [f]) 1 (by norm_num [Icc])
  convert h using 1 <;> norm_num [x, gronwallBound]
