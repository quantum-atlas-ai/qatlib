/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Quartic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polynomial scaling at the rate of equation (7)

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Foundations.WalkReduction


namespace Spectrum

open Matrix CubicSpectrum
variable {n γ x z s t : ℝ}

/-- Rate divided by z squared, where z is the inverse square root of n. -/
def prefactor (z : ℝ) := 1/3 + 7/6*z^2

/-- The exact (6) determinant as a polynomial in z and the energy.
The rescaling avoids any denominator depending on the size. -/
def scaled (z x : ℝ) :=
  let a := prefactor z
  continuant (x+1) (x+a*(1-2*z^2)) (x+2*a*(1-4*z^2)) (x+3*a*(1-6*z^2))
    (3*a^2*z^2*(1-3*z^2)) (8*a^2*z^2*(1-4*z^2)) (9*a^2*z^2*(1-5*z^2))

/-- The cleared rate formula exactly matches the specified size. -/
theorem rescale (hn : 0 < n) (hz : n*z^2 = 1) :
    gammaC n = prefactor z * z^2 := by
  have h : z^2 = 1/n := by rw [eq_div_iff hn.ne',mul_comm,hz]
  rw [gammaC,prefactor,h]
  ring

/-- All four coefficients in the recurrence use the unmodified Hamiltonian. -/
theorem physical (hn : 0 < n) (hz : n*z^2 = 1) (x : ℝ) :
    char n (gammaC n) x = scaled z x := by
  have h (u : ℝ) : gammaC n * (n-u) = prefactor z * (1-u*z^2) := by
    rw [rescale hn hz]
    linear_combination prefactor z*hz
  have e (u : ℝ) : (gammaC n)^2 * (n-u) = (prefactor z)^2*z^2*(1-u*z^2) := by
    rw [sq,mul_assoc,h,rescale hn hz]
    ring
  unfold char scaled
  rw [h, mul_assoc 2, mul_assoc 3 (gammaC n), h,h,
    mul_assoc 3 ((gammaC n)^2),mul_assoc 8 ((gammaC n)^2),mul_assoc 9 ((gammaC n)^2),e,e,e]
  simp only [mul_assoc]

/-- Inverse square-root substitution for the integer family. -/
theorem at_size (hn : 0 < n) (x : ℝ) :
    char n (gammaC n) x = scaled (Real.sqrt n)⁻¹ x := by
  apply physical hn
  rw [inv_pow,Real.sq_sqrt hn.le,mul_inv_cancel₀ hn.ne']

/-- The central branch includes the second-order shift of the exact restriction. -/
def axis (z : ℝ) := -1 - z^2/2 + 13/4*z^4

/-- Rescaled gap parameter, separately from the central energy. -/
def level (z s : ℝ) := axis z + s*z^3

/-- Strict order of the energy coordinate. -/
theorem level_order (hz : 0 < z) (h : s < t) : level z s < level z t :=
  add_lt_add_right (mul_lt_mul_of_pos_right h (by positivity)) _

end Spectrum

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
