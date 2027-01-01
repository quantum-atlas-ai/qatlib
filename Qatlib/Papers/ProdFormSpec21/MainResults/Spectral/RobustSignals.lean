/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.RotatedResponse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two actual Born signals and the corresponding arctangent readout
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath.QubitPauli

/-- The normalized quadrature factor has squared norm
one half. -/
theorem half_weight : ‖(1+Complex.I)/2‖^2 = 1/2 := by
  rw [norm_div,div_pow,Complex.sq_norm,Complex.normSq_apply]
  norm_num

/-- The two real signal components in the quadrature
measurement have a cross term containing the residual
rotation. -/
theorem signal_norm (δ t : ℝ) :
    ‖(Real.cos t:ℂ)-phase (-2*δ)*(Real.sin t:ℂ)‖^2 =
      1-Real.sin (2*t)*Real.cos (2*δ) := by
  have hc := Real.sin_sq_add_cos_sq (2*δ)
  have ht := Real.sin_sq_add_cos_sq t
  rw [phase_trig,show -2*δ = -(2*δ) by ring,Real.cos_neg,Real.sin_neg,Real.sin_two_mul t,
    Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
    Complex.I_im]
  linarith only [ht,congrArg (fun x => x*Real.sin t^2) hc]

/-- The two centered Born probabilities. Only the
quadrature component is attenuated. -/
theorem robust_signals (δ t : ℝ) :
    2*‖response (rotatedEvolution δ t) 1‖^2-1 = Real.cos (2*t) ∧
    2*‖response (rotatedEvolution δ t) Complex.I‖^2-1 =
      -Real.sin (2*t)*Real.cos (2*δ) := by
  constructor
  · rw [(rotated_pair δ t).1,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.cos_two_mul]
  rw [rotated_quadrature,norm_mul,mul_pow,half_weight,signal_norm]
  ring

/-- Arctangent readout from the two measured probabilities
in Appendix G, using the denominator from its tangent
identity. Arguments are in radians. -/
def robustAngle (U : Matrix (Fin 2) (Fin 2) ℂ) :=
  Real.arctan ((2*‖response U Complex.I‖^2-1)/(2*‖response U 1‖^2-1))

/-- The resulting angle on an actual conjugated evolution. -/
theorem robust_angle (δ t : ℝ) :
    robustAngle (rotatedEvolution δ t) =
      Real.arctan (-Real.sin (2*t)*Real.cos (2*δ)/Real.cos (2*t)) := by
  rw [robustAngle,(robust_signals δ t).1,(robust_signals δ t).2]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
