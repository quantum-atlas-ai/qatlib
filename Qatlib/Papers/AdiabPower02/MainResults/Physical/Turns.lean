/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.NandNetwork
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Angular precision in turns and a fixed two-direction phase alphabet

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator
variable {n m r k b : ℕ} {T δ ε a s t : ℝ}


namespace Gates

/-- A unit complex phase, with the argument measured in full turns. -/
def turn (x : ℝ) := Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))

/-- All phases have unit modulus. -/
theorem turn_norm (x : ℝ) : ‖turn x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

/-- Successive phases add their arguments. -/
theorem turn_add (x y : ℝ) : turn (x+y) = turn x * turn y := by
  simp only [turn,mul_add,Complex.ofReal_add,Complex.exp_add]

/-- A whole number of turns has no observable or global phase effect. -/
theorem turn_int (k : ℤ) : turn k = 1 := by
  unfold turn
  rw [← Complex.exp_int_mul_two_pi_mul_I k]
  congr 1
  push_cast
  ring

/-- The ordinary Euclidean chord is at most the intervening arc length. -/
theorem chord (x y : ℝ) : ‖turn x - turn y‖ ≤ 2 * Real.pi * |x-y| := by
  have he : turn x - turn y = (turn (x-y)-1) * turn y := by
    rw [sub_mul,← turn_add,sub_add_cancel,one_mul]
  rw [he,norm_mul,turn_norm,mul_one]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]

/-- Number of turns required for a computational-basis diagonal entry. -/
def angle (t c : ℝ) := -(t*c)/(2*Real.pi)

/-- This reproduces the full complex phase, including its sign and scalar part. -/
theorem ideal_phase (t c : ℝ) :
    turn (angle t c) = NormedSpace.exp ((-Complex.I * (t : ℂ)) * (c : ℂ)) := by
  rw [turn,angle,mul_div_cancel₀ _ (by positivity : 2*Real.pi ≠ 0),← Complex.exp_eq_exp_ℂ]
  congr 1
  push_cast
  ring

end Gates

end Qatlib.Papers.AdiabPower02.MainResults.Physical
