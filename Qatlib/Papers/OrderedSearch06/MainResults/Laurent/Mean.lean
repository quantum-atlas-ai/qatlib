/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.LaurentDefs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Normalization by the integral in Eq. (23)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Laurent

open Qatlib.Papers.OrderedSearch06.LaurentDefs
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

variable {n : ℕ}


open scoped Real

/-- Over the printed interval a nonzero integer frequency integrates to zero. -/
theorem mode_integral (j : ℤ) :
    (∫ x : ℝ in 0..2*π, Complex.exp (x * Complex.I) ^ j) =
      if j = 0 then (2 * π : ℂ) else 0 := by
  by_cases hj : j = 0
  · subst j
    simp [intervalIntegral.integral_const,Complex.real_smul]
  have hc : (j : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hj) Complex.I_ne_zero
  have he (x : ℝ) : Complex.exp (x * Complex.I) ^ j =
      Complex.exp (j * Complex.I * x) := by
    rw [← Complex.exp_int_mul]
    congr 1
    ring
  simp_rw [he]
  rw [integral_exp_mul_complex hc,ite_eq_right hj]
  push_cast
  rw [show (j : ℂ) * Complex.I * (2 * π) = j * (2 * π * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I]
  simp

/-- Normalized angular integral of the full two-sided Laurent expression
over one turn, as in the source. -/
def angularMean (n : ℕ) (q : ℤ → ℂ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ x : ℝ in 0..2*π, paperLaurent n q (Complex.exp (x * Complex.I))

/-- The integral in (23) is exactly the constant coefficient for every
positive size, without any symmetry or sign assumptions on the data. -/
theorem angular_mean (hn : 0 < n) (q : ℤ → ℂ) : angularMean n q = q 0 := by
  have hi (j : ℤ) : IntervalIntegrable
      (fun x : ℝ => q j * Complex.exp (x * Complex.I) ^ j) MeasureTheory.volume 0 (2*π) := by
    simp_rw [← Complex.exp_int_mul]
    apply Continuous.intervalIntegrable
    fun_prop
  unfold angularMean paperLaurent
  rw [intervalIntegral.integral_finsetSum (f := fun j (x : ℝ) =>
    q j * Complex.exp (x * Complex.I)^j) (fun j _ => hi j)]
  simp_rw [intervalIntegral.integral_const_mul,mode_integral]
  rw [Finset.sum_eq_single (0 : ℤ)]
  · have h : (2 * π : ℂ) ≠ 0 := mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [ite_eq_left rfl,mul_comm (q 0),← mul_assoc,inv_mul_cancel₀ h,one_mul]
  · intro j _ hj
    simp [hj]
  · intro h
    exact (h (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)).elim

end Qatlib.Papers.OrderedSearch06.MainResults.Laurent
