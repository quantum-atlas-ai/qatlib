/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialSpeed
public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Recovering the effective generator and its two derivative paths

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


/-- Invert the real-linear map sending H to its skew generator at time y. -/
def recover (y : ℝ) (A : Matrix (Fin D) (Fin D) ℂ) := (-1/y) • rotate A

/-- Recover the Hamiltonian by applying the inverse to the integral formula. -/
theorem restore (he : Effective W F y) (hy : 0 < y) (hw : ‖W-1‖ < 1/4) :
    recover y (logarithm W) = F := by
  rw [recover,identifies he hy hw,rotate_scale,rotate_twice,smul_smul,
    div_mul_cancel₀ _ hy.ne',neg_one_smul,neg_neg]

/-- The recovery map divides norms by the duration. -/
theorem recover_norm (hy : 0 < y) (A : Matrix (Fin D) (Fin D) ℂ) :
    ‖recover y A‖ = ‖A‖/y := by
  rw [recover,norm_smul,rotate_norm,Real.norm_eq_abs,abs_div,abs_neg,abs_one,abs_of_pos hy]
  ring

/-- Differentiate a path in logarithm coordinates and divide by the fixed duration. -/
theorem recover_rule (y : ℝ) (hf : HasDerivAt f F s) :
    HasDerivAt (fun x => recover y (f x)) (recover y F) s := by
  simpa only [recover,rotate,Pi.smul_apply] using!
    ((hf.const_smul (-Complex.I)).const_smul (-1/y))

/-- A representative smooth near every admissible interpolation parameter. -/
def path (F G : Matrix (Fin D) (Fin D) ℂ) (y s : ℝ) :=
  recover y (logarithm (direct F G y s))

/-- Velocity of the actual principal path. -/
def slope (F G : Matrix (Fin D) (Fin D) ℂ) (y s : ℝ) :=
  recover y (differential (direct F G y s) (velocity F G y s))

/-- Acceleration of the actual principal path. -/
def secondPath (F G : Matrix (Fin D) (Fin D) ℂ) (y s : ℝ) :=
  recover y (acceleration (direct F G y s) (velocity F G y s) (curvature F G y s))

/-- The first derivative uses only the norm hypothesis at the point. -/
theorem slope_rule (hn : ‖direct F G y s-1‖ < 1) :
    HasDerivAt (path F G y) (slope F G y s) s :=
  recover_rule y (logarithm_rule (g:=velocity F G y) (Eventually.of_forall fun x =>
    ⟨velocity_rule F G y x,(curvature_rule F G y x).continuousAt⟩) hn)

/-- Likewise the exact second derivative at that point. -/
theorem secondPath_rule (hn : ‖direct F G y s-1‖ < 1) :
    HasDerivAt (slope F G y) (secondPath F G y s) s :=
  recover_rule y (differential_rule (f₁:=velocity F G y) (f₂:=curvature F G y)
    (Eventually.of_forall fun x =>
      ⟨velocity_rule F G y x,curvature_rule F G y x,curvature_continuous F G y x⟩) hn)

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
