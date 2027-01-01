/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialBase
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Differentiating the matrix logarithm integrand on a general path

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


/-- Derivative of inversion on an arbitrary invertible matrix. -/
theorem inverse (hu : IsUnit W) : HasFDerivAt Ring.inverse
    (-ContinuousLinearMap.mulLeftRight ℝ _ (Ring.inverse W) (Ring.inverse W)) W := by
  obtain ⟨w,rfl⟩ := hu
  simpa using (hasFDerivAt_ringInverse (𝕜:=ℝ) w)

/-- Continuity in both the endpoint and the chord coordinate at an admissible pair. -/
theorem continuous_left {α : Type*} [TopologicalSpace α] {z : α}
    {L : α → Matrix (Fin D) (Fin D) ℂ} {p : α → ℝ}
    (hl : ContinuousAt L z) (hp : ContinuousAt p z)
    (hn : ‖L z - 1‖ < 1) (ht : p z ∈ Icc (0:ℝ) 1) :
    ContinuousAt (fun x => left (L x) (p x)) z := by
  have hc : ContinuousAt (fun x => chord (L x) (p x)) z :=
    continuousAt_const.add (hp.smul (hl.sub continuousAt_const))
  exact (inverse (invertible hn ht)).continuousAt.comp (f:=fun x => chord (L x) (p x)) hc

/-- Derivative of the inverse with respect to the endpoint. -/
theorem derivative_left (hf : HasDerivAt f F s)
    (hn : ‖f s-1‖ < 1) (ht : τ ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun x => left (f x) τ) ((-τ) • (left (f s) τ * F * left (f s) τ)) s := by
  have hh := ((hf.sub_const 1).const_smul τ).const_add (1 : Matrix (Fin D) (Fin D) ℂ)
  have he := (inverse (invertible hn ht)).comp_hasDerivAt s hh
  simpa only [Function.comp_def,_root_.neg_apply,ContinuousLinearMap.mulLeftRight_apply,
    Matrix.mul_smul,Matrix.smul_mul,neg_smul,chord,left,Pi.smul_apply] using! he

/-- Integrand of the logarithm with value zero at the identity. -/
def integrand (W : Matrix (Fin D) (Fin D) ℂ) (τ : ℝ) := (W-1)*left W τ

/-- First divided difference at a matrix argument, in integral form. -/
def first (W X : Matrix (Fin D) (Fin D) ℂ) (τ : ℝ) := left W τ * X * left W τ

/-- Second derivative integrand, including the second derivative of the path. -/
def second (W X Y : Matrix (Fin D) (Fin D) ℂ) (τ : ℝ) :=
  left W τ * (Y - (2*τ) • (X * left W τ * X)) * left W τ

/-- Cancellation of the variable factor in the derivative gives two resolvents. -/
theorem first_rule (hf : HasDerivAt f F s) (hn : ‖f s-1‖ < 1) (ht : τ ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun x => integrand (f x) τ) (first (f s) F τ) s := by
  convert! (hf.sub_const 1).mul (derivative_left hf hn ht) using 1
  change left (f s) τ * F * left (f s) τ = _
  conv_lhs => lhs; lhs; rw [left_shift hn ht]
  simp only [sub_mul,one_mul,Matrix.smul_mul,Matrix.mul_smul]
  simp only [mul_assoc]
  module

/-- The two differentiated inverse factors give the same ordered product. -/
theorem second_rule (hf : HasDerivAt f (g s) s) (hg : HasDerivAt g G s)
    (hn : ‖f s-1‖ < 1) (ht : τ ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun x => first (f x) (g x) τ) (second (f s) (g s) G τ) s := by
  have hl := derivative_left hf hn ht
  convert! (hl.mul hg).mul hl using 1
  simp only [second,sub_mul,mul_sub,add_mul,Matrix.smul_mul,Matrix.mul_smul]
  simp only [Pi.mul_apply,mul_assoc]
  module

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
