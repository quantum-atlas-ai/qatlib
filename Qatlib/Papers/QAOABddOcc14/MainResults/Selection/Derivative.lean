/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Selection.Critical
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Differentiate the exact local Fourier representation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Selection

variable {n : ℕ}

open scoped BigOperators
open Incidence Readout

variable {A : E3Instance n} {p : Triple n} {D : ℕ}

open Polynomial Polynomial.Chebyshev

/-- Contribution of one present clause to the derivative. -/
theorem local_deriv (hp : p ∈ presentTriples A) (γ : ℝ) :
    HasDerivAt (fun g => signal A g p) ((part A p).eval (Real.cos γ)) γ := by
  simp_rw [expansion hp,part_eval,Fintype.expect_eq_sum_div_card]
  apply HasDerivAt.div_const
  have h (x : Row A p) :
      HasDerivAt (fun g => signed x * Real.sin (↑(freq x) * g))
        (signed x * (freq x:ℝ) * Real.cos (↑(freq x) * γ)) γ := by
    have he := (((hasDerivAt_id' γ).const_mul (freq x:ℝ)).sin).const_mul (signed x)
    convert he using 1
    ring
  exact HasDerivAt.fun_sum fun x _ => h x

/-- The one-angle physical objective of (7). -/
def value (A : E3Instance n) (γ : ℝ) := qaoaExp A (-γ) (Real.pi/4)

/-- It can be evaluated entirely by using local input strings. -/
theorem local_value (A : E3Instance n) (γ : ℝ) :
    value A γ = 1/2 * ∑ p ∈ presentTriples A,
      𝔼 x : Row A p, signed x * Real.sin (↑(freq x) * γ) := by
  rw [value,physical]
  exact congrArg ((1/2:ℝ) * ·) (Finset.sum_congr rfl fun _ hp => expansion hp γ)

/-- All interior critical points are roots after the cosine substitution. -/
theorem derivative (A : E3Instance n) (γ : ℝ) :
    HasDerivAt (value A) ((critical A).eval (Real.cos γ)) γ := by
  rw [show value A = fun g => 1/2 * ∑ p ∈ presentTriples A, signal A g p from
    funext (physical A),critical,eval_mul,eval_C,eval_finsetSum]
  exact (HasDerivAt.fun_sum fun p hp => local_deriv hp γ).const_mul _

/-- This extends over the two closed endpoints of the search interval. -/
theorem continuous (A : E3Instance n) : Continuous (value A) :=
  continuous_iff_continuousAt.mpr fun γ => (derivative A γ).continuousAt

end Qatlib.Papers.QAOABddOcc14.MainResults.Selection
