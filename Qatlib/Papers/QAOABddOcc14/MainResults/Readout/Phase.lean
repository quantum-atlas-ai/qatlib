/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Readout.Columns
import Mathlib.Tactic.Push

@[expose] public section

/-!
# Evaluate the phase differences with the sign convention of Equation (7)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Readout

variable {n : ℕ}

open Real (pi)

/-- Relative phase between two strings, including the uniform input. -/
theorem relative (A : E3Instance n) (γ : ℝ) (x y : Basis n) :
    (starRingEnd ℂ) (phaseAmp A (-γ) x * plusAmp n) *
      (phaseAmp A (-γ) y * plusAmp n) =
    (((2 : ℝ)^n)⁻¹ : ℂ) *
      Complex.exp (((γ * (A.objectiveValue y - A.objectiveValue x) : ℝ) : ℂ) *
        Complex.I) := by
  have ha : (starRingEnd ℂ) (plusAmp n) * plusAmp n = (((2:ℝ)^n)⁻¹ : ℂ) := by
    rw [← Complex.normSq_eq_conj_mul_self,plusNorm]
    push_cast
    rfl
  rw [map_mul, mul_mul_mul_comm, mul_comm, ha]
  congr 1
  rw [phaseAmp,phaseAmp,← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp only [map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal]
  push_cast
  ring

/-- Each conjugate pair contributes a real sine. -/
theorem pair (A : E3Instance n) (γ : ℝ) (x y : Basis n) (d : ℤ) :
    ((Complex.I * (d : ℂ)) * ((starRingEnd ℂ) (phaseAmp A (-γ) x * plusAmp n) *
      (phaseAmp A (-γ) y * plusAmp n))).re =
    ((2:ℝ)^n)⁻¹ * (d * Real.sin (γ * (A.objectiveValue x - A.objectiveValue y))) := by
  rw [relative,show γ * (A.objectiveValue x - A.objectiveValue y) =
    -(γ * (A.objectiveValue y - A.objectiveValue x)) by ring,Real.sin_neg]
  rw [← Complex.ofReal_pow,← Complex.ofReal_inv]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
    Complex.exp_ofReal_mul_I_im]
  ring

/-- Exact real readout of the measured parity, before grouping incident
clauses. This formula uses the state at negative phase angle. -/
theorem parity (A : E3Instance n) (p : Triple n) (γ : ℝ) :
    (∑ z : Basis n, (E3Instance.clauseSign z p : ℝ) * measWeight A (-γ) (pi/4) z) =
    ((2:ℝ)^n)⁻¹ * ∑ x : Basis n, (E3Instance.clauseSign x p : ℝ) *
      Real.sin (γ * (A.objectiveValue x - A.objectiveValue (flip p.sites x))) := by
  have he := congrArg Complex.re (signed_moment A p γ)
  rw [Complex.re_sum,Complex.re_sum] at he
  simp_rw [pair] at he
  rw [Finset.mul_sum]
  simpa only [Complex.mul_re,Complex.intCast_re,Complex.intCast_im,
    Complex.ofReal_re,zero_mul,sub_zero] using he

end Qatlib.Papers.QAOABddOcc14.MainResults.Readout
