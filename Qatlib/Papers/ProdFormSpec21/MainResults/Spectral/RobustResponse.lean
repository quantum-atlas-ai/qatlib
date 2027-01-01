/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.RobustInputs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Amplitudes of the two measurement preparations in Appendix G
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

/-- The two physical outcomes are obtained by testing the
positive X eigenstate after evolution from the indicated
balanced state. -/
def response (U : Matrix (Fin 2) (Fin 2) ℂ) (a : ℂ) :=
  ⟪balanced 1,act U (balanced a)⟫_ℂ

/-- The normalization of a balanced input contributes
one half when used for both preparation and measurement. -/
theorem balanced_factor :
    star (((Real.sqrt 2:ℝ):ℂ)⁻¹)*((Real.sqrt 2:ℝ):ℂ)⁻¹ = 1/2 := by
  have hh : ((Real.sqrt 2:ℝ):ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [RCLike.star_def,map_inv₀,Complex.conj_ofReal,← mul_inv,← sq,hh,one_div]

/-- Exact amplitude of the Z evolution before any
Trotterization, allowing both input phases. -/
theorem z_response (t : ℝ) (a : ℂ) :
    response (HamiltonianEvolution pauliZ t) a = (phase (-t)+a*phase t)/2 := by
  have h₀ := eigenphase (z_energies 0) t
  have h₁ := eigenphase (z_energies 1) t
  norm_num [zEnergy] at h₀ h₁
  rw [response,balanced,balanced,one_smul,map_smul,map_add,map_smul,h₀,h₁,
    inner_smul_left,starRingEnd_apply,inner_smul_right,← mul_assoc,balanced_factor]
  simp only [inner_add_left,inner_add_right,inner_smul_right,computational.inner_eq_ite]
  norm_num
  ring

/-- Signed angle form of the unit complex phase. -/
theorem phase_trig (t : ℝ) :
    phase t = (Real.cos t:ℂ)+(Real.sin t:ℂ)*Complex.I := by
  rw [phase,mul_comm Complex.I,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]

/-- Exact in-phase and opposite-phase amplitudes. -/
theorem z_pair (t : ℝ) :
    response (HamiltonianEvolution pauliZ t) 1 = Real.cos t ∧
    response (HamiltonianEvolution pauliZ t) (-1) = -(Real.sin t:ℂ)*Complex.I := by
  rw [z_response,z_response,phase_trig,phase_trig,Real.sin_neg,Real.cos_neg,Complex.ofReal_neg]
  constructor <;> ring

/-- Testing the quadrature input is a linear combination
of the two X-eigenstate responses. -/
theorem quadrature_response (U : Matrix (Fin 2) (Fin 2) ℂ) :
    response U Complex.I = (1+Complex.I)/2*response U 1 +
      (1-Complex.I)/2*response U (-1) := by
  rw [response,quadrature,map_add,map_smul,map_smul,inner_add_right,
    inner_smul_right,inner_smul_right]
  rfl

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
