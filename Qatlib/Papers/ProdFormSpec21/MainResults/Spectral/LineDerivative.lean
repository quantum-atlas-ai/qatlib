/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LineSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Norm control of the moving line and resolvent derivatives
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
variable {i j : Fin D} {J : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
open Set Filter
open scoped Topology
variable {K K₁ K₂ P₁ R₁ A₁ U₁ : ℝ → Matrix (Fin D) (Fin D) ℂ} {η : ℝ → ℝ}


/-- Centering the Hamiltonian derivative costs at most a
factor of two in norm. This follows from a difference
estimate before taking limits. -/
theorem shifted_derivative_bound (hk : ∀ s, (K s).IsHermitian)
    (h₁ : HasDerivAt K H s) (h₂ : HasDerivAt (shifted hk i) Y s) :
    ‖Y‖ ≤ 2*‖H‖ := by
  refine le_of_tendsto_of_tendsto h₂.tendsto_slope.norm
    (h₁.tendsto_slope.norm.const_mul 2) (Eventually.of_forall fun t => ?_)
  simp only [slope_def_module,norm_smul]
  exact (mul_le_mul_of_nonneg_left (shifted_difference hk i s t)
    (norm_nonneg _)).trans_eq (by ring)

/-- The scalar energy correction drops out of the
off-diagonal derivative of the spectral projection. -/
theorem line_rate_center (hc : Complement A P R g) (H : Matrix (Fin D) (Fin D) ℂ)
    (a : ℂ) : lineRate P R (center H a) = lineRate P R H := by
  obtain ⟨_,_,_,_,_,hrp,hpr,_⟩ := hc
  simp only [lineRate,center,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    mul_one,hpr,hrp,smul_zero,sub_zero]

/-- A unit perturbation of the Hamiltonian changes the
projector at rate at most two inverse gaps. -/
theorem line_rate_bound (hc : Complement A P R g) (H : Matrix (Fin D) (Fin D) ℂ) :
    ‖lineRate P R H‖ ≤ 2*‖H‖/g := by
  obtain ⟨_,hp,hr,_⟩ := hc
  rw [lineRate,norm_neg]
  exact (norm_add_le _ _).trans ((add_le_add (mul_bound (mul_bound hp le_rfl) hr)
    (mul_bound (mul_bound hr le_rfl) hp)).trans_eq (by ring))

/-- The corresponding complementary resolvent derivative
costs at most six times the perturbation divided by the
square of the gap. -/
theorem inverse_rate_bound (hc : Complement A P R g) (hy : ‖Y‖ ≤ 2*‖H‖) :
    ‖inverseRate R Y (lineRate P R H)‖ ≤ 6*‖H‖/g^2 := by
  have hj := line_rate_bound hc H
  obtain ⟨_,_,hr,_⟩ := hc
  rw [inverseRate,norm_neg]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (mul_bound (mul_bound hr hy) hr) (mul_bound hr hj)))
      (mul_bound hj hr)).trans_eq (by ring))

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
