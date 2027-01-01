/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Star
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rate truncation and the two independent characteristic equations

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {m k p : ℕ} {a b d t x g w γ u v : ℝ}


namespace Leading

/-- The quantity Mγ after using the printed rate through the M^(-3)
term, with x=1/M and d=3 or d=4. -/
def rate (d x : ℝ) := 2-2*d*x+4*d^2*x^2

/-- The common expansion through order three. -/
def third (d x : ℝ) := -2-10*d^3*x^3

/-- Polynomial for the background star with total squared coupling d g²x. -/
def background (d x t : ℝ) := t^2+rate d x*t-d*(rate d x)^2*x

/-- Cubic for the nonzero marked branch. -/
def marked (d x t : ℝ) := cubic d (rate d x) ((rate d x)^2*x) t

/-- The negative background root in dimensionless variables. -/
def backgroundRoot (d x : ℝ) := -rate d x * (1+Real.sqrt (1+4*d*x))/2

/-- The printed polynomial for the rate stays positive. -/
theorem rate_pos (d x : ℝ) : 0 < rate d x := by
  unfold rate
  nlinarith [sq_nonneg (2*d*x-1/2)]

/-- The background eigenvalue obeys its actual quadratic. -/
theorem background_zero (hd : 0 < d) (hx : 0 < x) :
    background d x (backgroundRoot d x) = 0 := by
  unfold background backgroundRoot
  linear_combination (rate d x)^2/4 * Real.sq_sqrt (by positivity : 0 ≤ 1+4*d*x)

/-- Identifying the negative root uniquely. -/
theorem negative_root (hd : 0 < d) (hx : 0 < x) (ht : t < 0)
    (he : background d x t = 0) : t = backgroundRoot d x := by
  have hu := background_zero hd hx
  have hs : 1 ≤ Real.sqrt (1+4*d*x) :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
  have hn : backgroundRoot d x ≤ -rate d x := by
    unfold backgroundRoot
    nlinarith [rate_pos d x]
  have h₀ : (t - backgroundRoot d x)*(t+backgroundRoot d x+rate d x) = 0 := by
    unfold background at he hu
    linear_combination he - hu
  exact sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_right (by linarith))

/-- Residual after dividing the background equation at the common
truncation by x^4. This polynomial extends continuously to zero. -/
def backgroundTail (d x : ℝ) := 36*d^4-56*d^5*x+100*d^6*x^2

/-- Exact residual, including all higher powers. -/
theorem background_third (d x : ℝ) :
    background d x (third d x) = x^4*backgroundTail d x := by
  unfold background third rate backgroundTail
  ring

/-- Exact quotient of the cubic residual by x^4 at the trial root. -/
def markedTail (d x : ℝ) :=
  -36*d^4-40*d^3+(56*d^5+80*d^4)*x+(-100*d^6-200*d^5)*x^2+
  (-360*d^7+160*d^6)*x^3+(560*d^8-160*d^7)*x^4-1000*d^9*x^5

/-- The common cubic truncation has a fourth-order remainder. -/
theorem marked_third (d x : ℝ) :
    marked d x (third d x) = x^4*markedTail d x := by
  unfold marked third cubic rate markedTail
  ring

end Leading

end Qatlib.Papers.WongMultimark16.Search.Physical
