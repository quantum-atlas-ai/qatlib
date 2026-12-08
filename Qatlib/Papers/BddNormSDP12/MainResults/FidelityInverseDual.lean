/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.BddNormSDP12.MainResults.SourceFidelity

@[expose] public section

/-! The inverse fidelity dual and the product formula in [Watrous2013], Section 2.1. -/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.SdpDuality.StrongDuality
open scoped ComplexOrder InnerProductSpace

namespace Qatlib.Papers.BddNormSDP12.MainResults

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The positive definite inverse-dual values in [Watrous2013], Equation (6). -/
theorem fidelity_inverse_dual_value {P Q : HermitianMat I ℂ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    IsGLB {a : ℝ | ∃ Y : HermitianMat I ℂ, Y.mat.PosDef ∧
      (1 / 2 : ℝ) * ⟪P, Y⟫_ℝ + (1 / 2 : ℝ) * ⟪Q, Y⁻¹⟫_ℝ = a} (rootFidelity P Q) := by
  have h := (fidelity_source_rootFidelity hP hQ).2.1
  constructor
  · rintro a ⟨Y, hY, rfl⟩
    apply h.1
    exact ⟨Y, Y⁻¹, (fidelityDualBlock_iff_inverse_slack Y Y⁻¹).2 ⟨hY, by simp⟩, rfl⟩
  · intro v hv
    apply h.2
    rintro a ⟨Y, Z, hYZ, rfl⟩
    obtain ⟨hY, hslack⟩ := (fidelityDualBlock_iff_inverse_slack Y Z).1 hYZ
    have hpair := HermitianMat.inner_ge_zero hQ hslack
    rw [inner_sub_right] at hpair
    exact (hv ⟨Y, hY, rfl⟩).trans (by linarith)

/-- Scaling a positive definite inverse-dual variable by a strictly positive real
has the reciprocal action on its inverse. -/
theorem fidelity_inverse_smul (Y : HermitianMat I ℂ) (hY : Y.mat.PosDef)
    {c : ℝ} (hc : 0 < c) : (c • Y)⁻¹ = c⁻¹ • Y⁻¹ := by
  apply HermitianMat.ext
  simp only [HermitianMat.mat_inv, HermitianMat.mat_smul]
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  let : Invertible (c : ℂ) := invertibleOfNonzero hcC
  have hunit : IsUnit Y.mat.det := (Matrix.isUnit_iff_isUnit_det Y.mat).mp hY.isUnit
  rw [show c • Y.mat = (c : ℂ) • Y.mat by ext i j; rfl,
    Matrix.inv_smul _ _ hunit, invOf_eq_inv]
  ext i j
  simp [Complex.real_smul]

/-- The two real pairings used in the balancing argument are nonnegative,
even at singular primal inputs. -/
theorem fidelity_inverse_pairings_nonneg {P Q Y : HermitianMat I ℂ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hY : Y.mat.PosDef) :
    0 ≤ ⟪P,Y⟫_ℝ ∧ 0 ≤ ⟪Q,Y⁻¹⟫_ℝ := by
  have hInv : 0 ≤ fidelityDualBlock Y Y⁻¹ :=
    (fidelityDualBlock_iff_inverse_slack Y Y⁻¹).2 ⟨hY, by simp⟩
  have hdiag := weightedDualBlock_diagonal_nonneg (C := (1 : Matrix I I ℂ)) hInv
  exact ⟨HermitianMat.inner_ge_zero hP hdiag.1, HermitianMat.inner_ge_zero hQ hdiag.2⟩

/-- Rescaling both nonnegative terms in the fidelity dual bounds any common
lower bound by the geometric mean, including when one of the terms vanishes. -/
private theorem squared_le_product_of_scaling {a b f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : 0 ≤ f)
    (h : ∀ c : ℝ, 0 < c → f ≤ (c * a + c⁻¹ * b) / 2) :
    f ^ 2 ≤ a * b := by
  by_cases hfa : f = 0
  · simpa [hfa] using mul_nonneg ha hb
  have hfp : 0 < f := lt_of_le_of_ne hf (Ne.symm hfa)
  by_cases ha0 : a = 0
  · let c := b / f + 1
    have hc : 0 < c := by dsimp [c]; positivity
    have hc' : b ≤ f * c := by dsimp [c]; field_simp; nlinarith
    have hterm : c⁻¹ * b ≤ f := by
      rw [← div_eq_inv_mul, div_le_iff₀ hc]
      exact hc'
    have hh := h c hc
    rw [ha0, mul_zero, zero_add] at hh
    exfalso
    linarith
  by_cases hb0 : b = 0
  · let c := f / (a + 1)
    have hc : 0 < c := by dsimp [c]; positivity
    have hterm : c * a ≤ f := by
      dsimp [c]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have hh := h c hc
    rw [hb0, mul_zero, add_zero] at hh
    exfalso
    linarith
  let r := Real.sqrt (a*b)
  have ha' := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb' := lt_of_le_of_ne hb (Ne.symm hb0)
  have hr : 0 < r := Real.sqrt_pos.2 (mul_pos ha' hb')
  have hr2 : r ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha hb)
  let c := r / a
  have hc : 0 < c := div_pos hr ha'
  have hc₁ : c * a = r := div_mul_cancel₀ r ha0
  have hc₂ : c⁻¹ * b = r := by
    rw [← div_eq_inv_mul, div_eq_iff hc.ne']
    have haux := congrArg (fun t : ℝ => t * r) hc₁
    apply mul_right_cancel₀ ha0
    nlinarith [haux]
  have hfr : f ≤ r := by
    simpa [hc₁, hc₂, ← two_mul] using h c hc
  nlinarith [mul_nonneg (sub_nonneg.2 hfr) (add_nonneg hr.le hf)]

/-- Alberti's fidelity product formula, including the singular input cases of
[Watrous2013], Theorem 3. -/
theorem fidelity_product_dual_value {P Q : HermitianMat I ℂ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    IsGLB {a : ℝ | ∃ Y : HermitianMat I ℂ, Y.mat.PosDef ∧
      ⟪P,Y⟫_ℝ * ⟪Q,Y⁻¹⟫_ℝ = a} ((rootFidelity P Q) ^ 2) := by
  have h := fidelity_inverse_dual_value hP hQ
  have hf : 0 ≤ rootFidelity P Q := by
    apply h.2
    rintro a ⟨Y, hY, rfl⟩
    obtain ⟨hp, hq⟩ := fidelity_inverse_pairings_nonneg hP hQ hY
    positivity
  constructor
  · rintro a ⟨Y, hY, rfl⟩
    obtain ⟨hp, hq⟩ := fidelity_inverse_pairings_nonneg hP hQ hY
    apply squared_le_product_of_scaling hp hq hf
    intro c hc
    have hPos : (c • Y).mat.PosDef := by
      rw [HermitianMat.mat_smul]
      exact hY.smul hc
    have hScaled := h.1 ⟨c • Y, hPos, rfl⟩
    rw [fidelity_inverse_smul Y hY hc, inner_smul_right, inner_smul_right] at hScaled
    linarith
  · intro a ha
    by_contra! hn
    have ha0 : 0 ≤ a := (sq_nonneg _).trans hn.le
    have hs : Real.sqrt a ≤ rootFidelity P Q := h.2 (by
      rintro x ⟨Y, hY, rfl⟩
      obtain ⟨hp, hq⟩ := fidelity_inverse_pairings_nonneg hP hQ hY
      have hProd : a ≤ ⟪P,Y⟫_ℝ * ⟪Q,Y⁻¹⟫_ℝ := ha ⟨Y,hY,rfl⟩
      have ham : 0 ≤ (1/2 : ℝ) * ⟪P,Y⟫_ℝ + (1/2 : ℝ) * ⟪Q,Y⁻¹⟫_ℝ := by positivity
      by_contra! hlt
      have hpos := mul_pos (sub_pos.2 hlt) (add_pos_of_nonneg_of_pos ham
        (ham.trans_lt hlt))
      nlinarith [Real.sq_sqrt ha0, sq_nonneg (⟪P,Y⟫_ℝ - ⟪Q,Y⁻¹⟫_ℝ)])
    nlinarith [Real.sq_sqrt ha0, mul_nonneg (sub_nonneg.2 hs)
      (add_nonneg hf (Real.sqrt_nonneg a))]

end Qatlib.Papers.BddNormSDP12.MainResults
