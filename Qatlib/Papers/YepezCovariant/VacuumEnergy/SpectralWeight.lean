/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Sign of the spectral energy integral

[YepezCovariant2011], Eqs. (25b) and (26). The exponent under the energy
square root is even. At zero mass this leaves an absolute sine. The
signed primitive agrees on the first positive lobe and can be negative
at larger cutoffs; the integral of the printed energy density is positive.
A positive dimensional prefactor has been omitted throughout.
-/

@[expose] public section

namespace Qatlib.Papers.YepezCovariant

open MeasureTheory Set

/-- Dimensionless integrand of Eq. (25b), with mass parameter ε. -/
noncomputable def spectralWeight (ε x : ℝ) : ℝ :=
  x ^ 2 * Real.sqrt (Real.sin x ^ 2 + ε ^ 2 * Real.cos x ^ 2)

/-- The massless density includes the absolute value through the entire
integration domain. -/
theorem massless_weight (x : ℝ) : spectralWeight 0 x = x ^ 2 * |Real.sin x| := by
  simp [spectralWeight, Real.sqrt_sq_eq_abs]

/-- Every strictly positive cutoff gives positive total energy in (25b),
including at zero mass. -/
theorem cutoff_energy_pos (ε : ℝ) {K : ℝ} (hK : 0 < K) :
    0 < ∫ x in (0 : ℝ)..K, spectralWeight ε x := by
  apply intervalIntegral.integral_pos hK
  · unfold spectralWeight
    fun_prop
  · intro x _
    unfold spectralWeight
    positivity
  · let c := min K (Real.pi / 2)
    have hc : 0 < c := lt_min hK (by positivity)
    have hcπ : c < Real.pi := (min_le_right ..).trans_lt (by linarith [Real.pi_pos])
    have hs := Real.sin_pos_of_pos_of_lt_pi hc hcπ
    refine ⟨c, ⟨hc.le, min_le_left ..⟩, ?_⟩
    unfold spectralWeight
    positivity

/-- The expression differentiated in Eq. (26) is a primitive of the
signed integrand. -/
noncomputable def signedPrimitive (x : ℝ) : ℝ :=
  2 * x * Real.sin x - (x ^ 2 - 2) * Real.cos x

/-- Exact integral for the signed expression on any oriented interval. -/
theorem signed_cutoff_integral (a b : ℝ) :
    (∫ x in a..b, x ^ 2 * Real.sin x) = signedPrimitive b - signedPrimitive a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    unfold signedPrimitive
    have h := (((hasDerivAt_id x).const_mul 2).mul (Real.hasDerivAt_sin x)).sub
      ((((hasDerivAt_id x).pow 2).sub_const 2).mul (Real.hasDerivAt_cos x))
    convert h using 1
    · rfl
    · simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
      ring
  · exact (by fun_prop : Continuous (fun x : ℝ => x ^ 2 * Real.sin x)).intervalIntegrable _ _

/-- The printed primitive is valid up to the end of the first sine lobe. -/
theorem first_lobe_energy {K : ℝ} (hK : 0 ≤ K) (hπ : K ≤ Real.pi) :
    (∫ x in (0 : ℝ)..K, spectralWeight 0 x) = signedPrimitive K - signedPrimitive 0 := by
  rw [← signed_cutoff_integral]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le hK] at hx
  rw [massless_weight, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (hx.2.trans hπ))]

/-- At the explicit cutoff 2π the signed prediction is −4π² whereas
the massless integral of the source density is strictly positive. -/
theorem full_period_disagrees :
    signedPrimitive (2 * Real.pi) - signedPrimitive 0 = -4 * Real.pi ^ 2 ∧
      0 < ∫ x in (0 : ℝ)..(2 * Real.pi), spectralWeight 0 x := by
  refine ⟨?_, cutoff_energy_pos 0 (by positivity)⟩
  simp [signedPrimitive, Real.sin_two_pi, Real.cos_two_pi]
  ring

end Qatlib.Papers.YepezCovariant
