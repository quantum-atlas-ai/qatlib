/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Physical.State
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Uniform input, mixer eigenvector and continuity of the actual readout
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Physical

variable {n : ℕ}

open Matrix

/-- Each Pauli X fixes the uniform input of (3). -/
theorem X_plus (a : Fin n) :
    (Xop a) *ᵥ (fun _ => plusAmp n) = fun _ => plusAmp n := by
  funext z
  simp [Xop,Matrix.mulVec,dotProduct,ite_mul]

/-- Thus the sum B has eigenvalue n on the initial vector. -/
theorem B_plus (n : ℕ) :
    (Bmat n) *ᵥ (fun _ => plusAmp n) = (n:ℂ) • (fun _ => plusAmp n) := by
  rw [Bmat,Matrix.sum_mulVec]
  funext z
  simp [X_plus]

/-- The product mixer acts on the input by the n-th power of a unit scalar. -/
theorem row_sum (x : Basis n) (β : ℝ) :
    ∑ w : Basis n, mixAmp β x w = ((Real.cos β:ℂ) - Complex.I * Real.sin β)^n := by
  have h (b : Bool) : ∑ v, bitMixer β b v =
      (Real.cos β:ℂ) - Complex.I * Real.sin β := by
    cases b <;> simp [bitMixer,sub_eq_add_neg,add_comm]
  change (∑ w : Basis n, ∏ a : Fin n, bitMixer β (x a) (w a)) = _
  rw [← Fintype.prod_sum (fun a v => bitMixer β (x a) v)]
  simp only [h,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- Zero phase produces the uniform law at every mixer angle. -/
theorem uniform (A : E3Instance n) (β : ℝ) (x : Basis n) :
    measWeight A 0 β x = ((2:ℝ)^n)⁻¹ := by
  have h : Complex.normSq ((Real.cos β:ℂ) - Complex.I * Real.sin β) = 1 := by
    simp [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.sin_ofReal_re,Complex.cos_ofReal_re]
    nlinarith [Real.cos_sq_add_sin_sq β]
  simp only [measWeight,qaoaAmp,phaseAmp,Complex.ofReal_zero,mul_zero,neg_zero,zero_mul,
    Complex.exp_zero,mul_one,← Finset.sum_mul,row_sum,map_mul,map_pow,h,one_pow,one_mul,plusNorm]

/-- No discontinuity can turn a tiny phase into a fixed gain in success mass. -/
theorem continuous_weight (A : E3Instance n) (β : ℝ) (x : Basis n) :
    Continuous (fun γ => measWeight A γ β x) := by
  simp only [measWeight,Complex.normSq_eq_norm_sq,qaoaAmp,phaseAmp]
  fun_prop

end Qatlib.Papers.QAOABddOcc14.MainResults.Physical
