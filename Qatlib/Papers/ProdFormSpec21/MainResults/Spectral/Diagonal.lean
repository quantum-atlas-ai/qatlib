/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Project
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Residual transfer for an arbitrary interior spectral region
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Foundations.PureStateMath.BornBridge
open scoped InnerProductSpace
variable {u v w z : EuclideanSpace ℂ ι} {a b c : ℂ}
variable {e f : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)} {i j : ι} {J K : Finset ι}


/-- A normal operator described on an explicit orthonormal
basis. The labels need not be in increasing energy order. -/
def Diagonalizes (A : Matrix ι ι ℂ) (e : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (d : ι → ℂ) := ∀ i, act A (e i) = d i • e i

/-- Components of a diagonal action on an arbitrary vector. -/
theorem Diagonalizes.coeff {d : ι → ℂ} (h : Diagonalizes A e d)
    (v : EuclideanSpace ℂ ι) (i : ι) :
    ⟪e i,act A v⟫_ℂ = d i * ⟪e i,v⟫_ℂ := by
  calc
    _ = ⟪e i,act A (∑ j, ⟪e j,v⟫_ℂ • e j)⟫_ℂ := by rw [e.sum_repr']
    _ = _ := by
      simp only [map_sum,map_smul,h _,inner_sum,inner_smul_right,e.inner_eq_ite,
        mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      exact mul_comm _ _

/-- Every subfamily spans an invariant region, with a
projector commuting with the complete physical operator. -/
theorem Diagonalizes.commutes {d : ι → ℂ} (h : Diagonalizes A e d) (J : Finset ι) :
    A * region e J = region e J * A := by
  apply matrix_ext e
  intro i
  rw [act_mul,act_mul,region_basis,h i,map_smul,region_basis]
  by_cases hi : i ∈ J <;> simp [hi,h i]

/-- The norm of a residual controls the amplitude in every
spectral region separated from the proposed eigenvalue.
The region can be on both sides of an energy of interest. -/
theorem Diagonalizes.residual {d : ι → ℂ} (h : Diagonalizes A e d)
    (hg : 0 < gap) (hs : ∀ i ∈ J, gap ≤ ‖d i-a‖) (v : EuclideanSpace ℂ ι) :
    gap * ‖act (region e J) v‖ ≤ ‖act A v - a • v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow,← e.sum_sq_norm_inner_right,← e.sum_sq_norm_inner_right
    (act A v - a • v),Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [region_coeff,inner_sub_right,h.coeff,inner_smul_right,← sub_mul,norm_mul,mul_pow]
  by_cases hi : i ∈ J
  · rw [ite_eq_left hi]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg.le (hs i hi) 2) (sq_nonneg _)
  rw [ite_eq_right hi,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
  positivity

/-- An exact eigenvector of B has small projections onto
spectrally remote components of A under norm perturbation. -/
theorem Diagonalizes.transfer {d : ι → ℂ} (h : Diagonalizes A e d)
    (hg : 0 < gap) (hs : ∀ i ∈ J, gap ≤ ‖d i-a‖)
    (hv : ‖v‖ = 1) (he : act B v = a • v) :
    ‖act (region e J) v‖ ≤ ‖A-B‖ / gap := by
  rw [le_div_iff₀ hg,mul_comm]
  refine (h.residual hg hs v).trans ?_
  rw [← he,← act_sub]
  simpa only [hv,mul_one] using act_le (A-B) v

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
