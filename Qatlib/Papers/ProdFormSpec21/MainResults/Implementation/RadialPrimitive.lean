/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Evaluating the logarithmic differential in a commuting direction

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace Radial

open Set Filter MeasureTheory
open scoped Topology
variable {P Q R S U V W X Y Z F₁ F₂ G₁ G₂ : Matrix (Fin D) (Fin D) ℂ}
variable {p q w M d c b z ρ τ : ℝ}
variable {f g f₁ f₂ f₃ K K₁ K₂ : ℝ → Matrix (Fin D) (Fin D) ℂ}


/-- Differentiation in the integration coordinate. -/
theorem parameter_left (hw : ‖W-1‖ < 1) (ht : τ ∈ Icc (0:ℝ) 1) :
    HasDerivAt (left W) (-(left W τ * (W-1) * left W τ)) τ := by
  have hh := ((hasDerivAt_id' τ).smul_const (W-1)).const_add (1 : Matrix (Fin D) (Fin D) ℂ)
  have he := (inverse (invertible hw ht)).comp_hasDerivAt τ (f:=chord W)
    (by simpa only [one_smul] using! hh)
  simpa only [_root_.neg_apply,ContinuousLinearMap.mulLeftRight_apply,left] using! he

/-- The derivative of the weighted inverse is exactly its square. -/
theorem primitive (hw : ‖W-1‖ < 1) (ht : τ ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun r => r • left W r) (left W τ * left W τ) τ := by
  convert! (hasDerivAt_id' τ).smul (parameter_left hw ht) using 1
  conv_lhs => rhs; rw [left_shift hw ht]
  rw [mul_sub,mul_one,Matrix.mul_smul,smul_neg,one_smul,← mul_assoc,sub_eq_add_neg,add_comm]

/-- In directions commuting with W the integrand reduces to a single explicit derivative. -/
theorem commutative_integrand (hw : ‖W-1‖ < 1) (ht : τ ∈ Icc (0:ℝ) 1)
    (hc : W*X = X*W) :
    first W (W*X) τ = left W τ * left W τ * (W*X) := by
  have he : W*(W*X) = W*X*W := by rw [mul_assoc W X, hc]
  rw [first,mul_assoc,← transfer hw hw ht he,mul_assoc]

/-- The integral in the commuting direction W X equals X. -/
theorem commute_value (hw : ‖W-1‖ < 1) (hc : W*X = X*W) : differential W (W*X) = X := by
  let Y := fun r : ℝ => (r • left W r)*(W*X)
  have hd : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt Y (first W (W*X) t) t := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    rw [commutative_integrand hw ht hc]
    exact (primitive hw ht).mul_const _
  have hi : IntervalIntegrable (first W (W*X)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    have hh : ContinuousOn (left W) (Icc 0 1) :=
      fun t ht => (parameter_left hw ht).continuousAt.continuousWithinAt
    exact (hh.mul continuousOn_const).mul hh
  have he : left W 1 * W = 1 := by
    simpa [chord] using left_chord hw (show (1:ℝ) ∈ Icc (0:ℝ) 1 by simp)
  rw [differential,intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp only [Y,one_smul,zero_smul,zero_mul,sub_zero,← mul_assoc,he,one_mul]

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
