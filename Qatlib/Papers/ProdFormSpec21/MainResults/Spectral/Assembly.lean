/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.TheoremOne
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reconstruction from the actual orthonormal spectral data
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


/-- Reconstruct a Hermitian operator by its real eigenvalues
on the chosen orthonormal basis. -/
def assemble (e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D)))
    (u : Fin D → ℝ) := ∑ i, (u i:ℂ) • rankOne (e i).ofLp

/-- The reconstructed operator is Hermitian. -/
theorem assembled_hermitian (e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D)))
    (u : Fin D → ℝ) : (assemble e u).IsHermitian := by
  change (assemble e u)ᴴ = assemble e u
  rw [assemble,conjTranspose_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [conjTranspose_smul,(rank_hermitian _).eq]
  simp

/-- The prescription gives exactly the indicated eigenpairs,
including repeated real values. -/
theorem assembled_energies (e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D)))
    (u : Fin D → ℝ) : Energies (assemble e u) e u := by
  intro j
  rw [assemble,map_sum]
  simp only [_root_.sum_apply,map_smul,_root_.smul_apply,act_rank,
    e.inner_eq_ite,ite_smul,one_smul,zero_smul,smul_ite,smul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

/-- A bound on every real eigenvalue controls the operator
norm, with no dimension loss. -/
theorem Energies.norm_le (he : Energies F e u) (hx : 0 ≤ x) (h : ∀ i, |u i| ≤ x) :
    ‖F‖ ≤ x := by
  rw [← act_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ hx
  intro v
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← e.sum_sq_norm_inner_right,mul_pow,← e.sum_sq_norm_inner_right v,Finset.mul_sum]
  have hd : Diagonalizes F e (fun i => (u i:ℂ)) := he
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [hd.coeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h i) 2) (sq_nonneg _)

/-- Reconstructing a generator with the right phases
recovers the given one-step unitary on all inputs. -/
theorem reconstructed (h : Diagonalizes S e (phases u t)) :
    HamiltonianEvolution (assemble e u) t = S :=
  matrix_ext e (fun i => ((assembled_energies e u).evolution t i).trans (h i).symm)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
