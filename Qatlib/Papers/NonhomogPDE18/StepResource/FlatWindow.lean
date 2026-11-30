/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section

/-!
# The finite-width step resource in continuous-variable inversion

Construct the step state of [ArrazolaEtAl2019], Eq. (A4), as a complex
Lebesgue L² class. Compute its exact norm and the Born mass of a subwindow.
The interval convention at zero affects only a null set. State preparation
cost and the subsequent inversion circuit are outside the model.

[Fixed preprint](https://arxiv.org/abs/1809.02622v1)
-/

set_option autoImplicit false

namespace Qatlib.Papers.NonhomogPDE18.StepResource

open MeasureTheory Set

/-- The flat wavefunction of height `1 / √L` on the interval from zero to `L`. -/
noncomputable def stepState (L : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (measurableSet_Ioc (a := (0 : ℝ)) (b := L))
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    ((Real.sqrt L : ℂ)⁻¹)

/-- The chosen L² representative agrees almost everywhere with the flat wavefunction. -/
theorem step_state_ae (L : ℝ) :
    ⇑(stepState L) =ᵐ[volume] (Ioc 0 L).indicator (fun _ => (Real.sqrt L : ℂ)⁻¹) :=
  indicatorConstLp_coeFn

/-- The finite-width state of Eq. (A4) has unit norm at every strictly positive width. -/
theorem norm_step_state {L : ℝ} (hL : 0 < L) : ‖stepState L‖ = 1 := by
  rw [stepState, norm_indicatorConstLp (by norm_num) (by norm_num), measureReal_def,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hL.le, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg L)]
  norm_num
  rw [← Real.sqrt_eq_rpow, inv_mul_cancel₀ (Real.sqrt_pos.2 hL).ne']

/-- The Born mass of a prefix of the window is its fraction of the total length. -/
theorem step_state_prefix_mass {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (haL : a ≤ L) :
    (∫ x in Ioc 0 a, ‖stepState L x‖ ^ 2) = a / L := by
  calc
    _ = ∫ _ in Ioc 0 a, ‖(Real.sqrt L : ℂ)⁻¹‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (step_state_ae L), ae_restrict_mem measurableSet_Ioc]
        with x hval hx
      have hxL : x ∈ Ioc 0 L := ⟨hx.1, hx.2.trans haL⟩
      rw [hval, indicator_of_mem hxL]
    _ = a / L := by
      rw [setIntegral_const, measureReal_def, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal ha, smul_eq_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg L), inv_pow, Real.sq_sqrt hL.le, div_eq_mul_inv]

end Qatlib.Papers.NonhomogPDE18.StepResource
