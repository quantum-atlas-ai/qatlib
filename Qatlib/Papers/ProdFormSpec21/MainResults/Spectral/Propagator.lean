/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.WaveDerivative
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Scaled Schrödinger propagation and its observable derivative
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


/-- Scalar coefficient of Schrödinger evolution in the
dimensionless parameter s. -/
def speed (t : ℝ) := -Complex.I*(t:ℂ)

/-- Scaled Schrödinger evolution from the identity. -/
def Propagates (K U : ℝ → Matrix (Fin D) (Fin D) ℂ) (t : ℝ) :=
  U 0 = 1 ∧ ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt U (speed t • (K s * U s)) s

/-- The coefficient is purely imaginary. -/
theorem speed_star (t : ℝ) : star (speed t) = -speed t := by
  simp [speed,mul_comm]

/-- The norm of the reciprocal coefficient is the
reciprocal total duration. -/
theorem reciprocal_speed (ht : 0 < t) : ‖(speed t)⁻¹‖ = 1/t := by
  rw [norm_inv,speed,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos ht,one_div]

/-- The derivative of the adjoint evolution has the
opposite sign and reversed multiplication order. -/
theorem backward_rate (h : HasDerivAt U₁ (speed t • (H*U₁ s)) s) (hh : H.IsHermitian) :
    HasDerivAt (fun u => (U₁ u)ᴴ) ((-speed t) • ((U₁ s)ᴴ*H)) s := by
  have he := h.star
  simp only [Matrix.star_eq_conjTranspose,conjTranspose_smul,conjTranspose_mul,hh.eq,
    speed_star] at he
  exact he

/-- Conjugation by the propagator transfers the operator
derivative to the covariant derivative with the physical
commutator and the signed time coefficient. -/
theorem moving_observable (h : HasDerivAt U₁ (speed t • (H*U₁ s)) s) (hh : H.IsHermitian)
    (hx : HasDerivAt K Y s) :
    HasDerivAt (fun u => (U₁ u)ᴴ*K u*U₁ u)
      ((U₁ s)ᴴ*(Y-speed t • pfComm H (K s))*U₁ s) s := by
  convert! ((backward_rate h hh).mul hx).mul h using 1
  simp only [pfComm,mul_sub,sub_mul,add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_assoc,Pi.mul_apply,neg_smul,neg_mul,smul_sub]
  abel

/-- A solution of the Hermitian matrix Schrödinger equation
is unitary on the whole interval. -/
theorem Propagates.unitary (hu : Propagates K U₁ t) (hk : ∀ s, (K s).IsHermitian)
    (hs : s ∈ Icc (0:ℝ) 1) : U₁ s ∈ unitaryGroup (Fin D) ℂ := by
  have hd (u : ℝ) (h : u ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun v => (U₁ v)ᴴ*U₁ v) 0 u := by
    have he := moving_observable (hu.2 u h) (hk u)
      (hasDerivAt_const u (1 : Matrix (Fin D) (Fin D) ℂ))
    simpa [pfComm] using he
  have hb := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u h => (hd u h).hasDerivWithinAt) (C := 0)
    (fun u _ => (norm_zero : ‖(0 : Matrix (Fin D) (Fin D) ℂ)‖ = 0).le) s hs
  rw [hu.1,conjTranspose_one,one_mul,zero_mul] at hb
  exact mem_unitaryGroup_iff'.mpr (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))))

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
