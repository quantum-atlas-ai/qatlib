/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoncommGibbs23.MainResults.Model
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The normalized Gaussian coefficient integral

[ChenKastoryanoGilyen2023], Lemma II.2 evaluates the real frequency integral
in Eq. (2.2). Completing the square separates the frequency difference,
the shifted frequency sum, and a translated Gaussian. This is the scalar
coefficient identity, with both Gaussian widths strictly positive.
-/

set_option autoImplicit false

namespace Qatlib.Papers.NoncommGibbs23.MainResults

open Qatlib.Papers.NoncommGibbs23.MainResults MeasureTheory

/-- Integration of the Gaussian transition weight against two normalized
Gaussian windows gives the closed-form Bohr coefficient of Eq. (2.3). -/
theorem gaussian_coefficient_eq_frequency_integral (σE σγ ωγ ν μ : ℝ)
    (hE : 0 < σE) (hγ : 0 < σγ) :
    gaussianCoeff σE σγ ωγ ν μ = (σE * Real.sqrt (2 * Real.pi))⁻¹ *
      ∫ ω : ℝ, gaussianWeight ω ωγ σγ * Real.exp (-(ω - ν) ^ 2 / (4 * σE ^ 2)) *
        Real.exp (-(ω - μ) ^ 2 / (4 * σE ^ 2)) := by
  let s := σE ^ 2 + σγ ^ 2
  let k := s / (2 * σE ^ 2 * σγ ^ 2)
  let m := (σγ ^ 2 * (ν + μ) / 2 - σE ^ 2 * ωγ) / s
  let a := -(ν + μ + 2 * ωγ) ^ 2 / (8 * s)
  let b := -(ν - μ) ^ 2 / (8 * σE ^ 2)
  have hs : 0 < s := by dsimp [s]; positivity
  have square (ω : ℝ) : -(ω + ωγ) ^ 2 / (2 * σγ ^ 2) +
      -(ω - ν) ^ 2 / (4 * σE ^ 2) + -(ω - μ) ^ 2 / (4 * σE ^ 2) =
      a + b + -k * (ω + -m) ^ 2 := by
    dsimp [a, b, k, m, s]
    field_simp [hE.ne', hγ.ne', show σE ^ 2 + σγ ^ 2 ≠ 0 from hs.ne']; ring
  have integrand (ω : ℝ) : gaussianWeight ω ωγ σγ *
      Real.exp (-(ω - ν) ^ 2 / (4 * σE ^ 2)) * Real.exp (-(ω - μ) ^ 2 / (4 * σE ^ 2)) =
        (Real.exp a * Real.exp b) * Real.exp (-k * (ω + -m) ^ 2) := by
    rw [gaussianWeight, ← Real.exp_add, ← Real.exp_add, square,
      Real.exp_add, Real.exp_add a b]
  simp_rw [integrand]
  rw [integral_const_mul,
    integral_add_right_eq_self (fun x : ℝ => Real.exp (-k * x ^ 2)) (-m), integral_gaussian]
  have hrad : Real.pi / k = ((σE ^ 2 * σγ ^ 2) * (2 * Real.pi)) / s := by
    dsimp [k]
    field_simp [hs.ne', hE.ne', hγ.ne']
  rw [hrad, Real.sqrt_div (by positivity : 0 ≤ σE ^ 2 * σγ ^ 2 * (2 * Real.pi)),
    Real.sqrt_mul (by positivity : 0 ≤ σE ^ 2 * σγ ^ 2), Real.sqrt_mul (sq_nonneg σE),
    Real.sqrt_sq hE.le, Real.sqrt_sq hγ.le]
  change σγ / Real.sqrt s * Real.exp a * Real.exp b = _
  field_simp [hE.ne', (Real.sqrt_pos.2 hs).ne',
    (Real.sqrt_pos.2 (by positivity : 0 < 2 * Real.pi)).ne']

end Qatlib.Papers.NoncommGibbs23.MainResults
