/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ZeroShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two physical input states used for robust phase readout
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

/-- The balanced superposition with relative coefficient a
used in the two measurements of Appendix G. -/
def balanced (a : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  (((Real.sqrt 2:ℝ):ℂ)⁻¹) • (computational 0 + a • computational 1)

/-- For every unit relative phase this is a physical
normalized vector. -/
theorem balanced_unit (ha : ‖a‖ = 1) : ‖balanced a‖ = 1 := by
  have h₀ := computational.orthonormal.1 0
  have h₁ := computational.orthonormal.1 1
  have h₂ := computational.inner_eq_zero (show (0:Fin 2) ≠ 1 by decide)
  have he := @norm_add_sq ℂ _ _ _ _ (computational 0) (a • computational 1)
  rw [inner_smul_right,h₂,mul_zero,h₀,norm_smul,h₁,ha] at he
  have hs : ‖computational 0 + a • computational 1‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _),he]
    norm_num
  rw [balanced,norm_smul,hs,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (by positivity)]

/-- The in-phase superposition is the positive X
eigenstate and its opposite is the negative X eigenstate. -/
theorem balanced_x (δ : ℝ) :
    act (HamiltonianEvolution pauliX δ) (balanced 1) = phase (-δ) • balanced 1 ∧
    act (HamiltonianEvolution pauliX δ) (balanced (-1)) = phase δ • balanced (-1) := by
  obtain ⟨ha,hb⟩ := x_eigenstates δ
  constructor
  · rw [balanced,map_smul,one_smul,ha,smul_comm]
  rw [balanced,map_smul,neg_one_smul,← sub_eq_add_neg,hb,smul_comm]

/-- The quadrature preparation β written in the same
two orthogonal X eigenstates as the implemented conjugation. -/
theorem quadrature :
    balanced Complex.I = ((1+Complex.I)/2) • balanced 1 +
      ((1-Complex.I)/2) • balanced (-1) := by
  rw [balanced,balanced,balanced,one_smul,neg_one_smul,
    smul_comm ((1+Complex.I)/2),smul_comm ((1-Complex.I)/2),← smul_add]
  congr 1
  rw [smul_add,smul_add,smul_neg,add_add_add_comm,← add_smul,← sub_eq_add_neg,← sub_smul,
    show (1+Complex.I)/2+(1-Complex.I)/2 = 1 by ring,
    show (1+Complex.I)/2-(1-Complex.I)/2 = Complex.I by ring,one_smul]

/-- The analyzer is an X eigenvector. A final X pulse
multiplies every amplitude it measures by a common phase. -/
theorem balanced_analyzer (δ : ℝ) (v : EuclideanSpace ℂ (Fin 2)) :
    ⟪balanced 1,act (HamiltonianEvolution pauliX δ) v⟫_ℂ =
      phase (-δ)*⟪balanced 1,v⟫_ℂ := by
  have hh : (HamiltonianEvolution pauliX δ)ᴴ = HamiltonianEvolution pauliX (-δ) := by
    simp [HamiltonianEvolution, ← Matrix.exp_conjTranspose,
      Matrix.conjTranspose_smul, RCLike.star_def]
  rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
    ← map_star,Matrix.star_eq_conjTranspose,hh,(balanced_x _).1,neg_neg,inner_smul_left,
    starRingEnd_apply,phase_star]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
