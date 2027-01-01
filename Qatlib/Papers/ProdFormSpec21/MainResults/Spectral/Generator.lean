/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LayerStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# First-derivative and exchange estimates for physical layers
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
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
open Set
open scoped Topology

/-- Multiplication by the common Schrödinger scalar −i. -/
def rotate (F : Matrix (Fin D) (Fin D) ℂ) := (-Complex.I) • F

/-- The scalar rotation preserves norm. -/
theorem rotate_norm (F : Matrix (Fin D) (Fin D) ℂ) : ‖rotate F‖ = ‖F‖ := by
  simp [rotate,norm_smul]

/-- Applying the Schrödinger scalar twice changes sign. -/
theorem rotate_twice (F : Matrix (Fin D) (Fin D) ℂ) : rotate (rotate F) = -F := by
  rw [rotate,rotate,← mul_smul,neg_mul_neg,Complex.I_mul_I,neg_one_smul]

/-- The physical exponential is an ordinary differentiable
path in the matrix algebra. -/
theorem generator_path (F : Matrix (Fin D) (Fin D) ℂ) :
    HamiltonianEvolution F = fun s : ℝ => NormedSpace.exp (s • rotate F) := by
  funext s
  unfold HamiltonianEvolution rotate
  congr 1
  ext i j
  simp [Matrix.smul_apply,Complex.real_smul]
  ring

/-- Actual matrix derivative of a physical layer exponential. -/
theorem generator_derivative (F : Matrix (Fin D) (Fin D) ℂ) (t : ℝ) :
    HasDerivAt (HamiltonianEvolution F) (rotate (F*HamiltonianEvolution F t)) t := by
  rw [generator_path]
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (rotate F) t
  simpa only [rotate,Matrix.smul_mul] using! h

/-- The distance of a physical layer from the identity is at
most the pulse duration times its generator norm. -/
theorem identity_distance (hf : F.IsHermitian) (ht : 0 ≤ t) :
    ‖HamiltonianEvolution F t - 1‖ ≤ t * ‖F‖ := by
  have h := hermitian_evolution_noncommuting_stability_fintype F 0 t hf isHermitian_zero
  simpa only [HamiltonianEvolution,smul_zero,NormedSpace.exp_zero,abs_of_nonneg ht,sub_zero]
    using! h

/-- Commuting a physical exponential past a matrix costs at
most the commutator norm of the two generators times duration. -/
theorem exchange (hf : F.IsHermitian) (ht : 0 ≤ t) (G : Matrix (Fin D) (Fin D) ℂ) :
    ‖pfComm (HamiltonianEvolution F t) G‖ ≤ t * ‖pfComm F G‖ := by
  let U := HamiltonianEvolution F t
  have hu := hamiltonianEvolution_unitary hf t
  have hi : Uᴴ*U = 1 := mem_unitaryGroup_iff'.mp hu
  have he : pfComm U G = (U*G*Uᴴ-G)*U := by
    rw [sub_mul,Matrix.mul_assoc (U*G),hi,mul_one]
    rfl
  change ‖pfComm U G‖ ≤ _
  rw [he,CStarRing.norm_mul_mem_unitary _ hu]
  simpa only [U,abs_of_nonneg ht] using! product_formula_conjugation_commutator D F G t hf

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
