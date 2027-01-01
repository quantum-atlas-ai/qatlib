/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LogControl
public import Qatlib.Foundations.Operator.Norms.OperatorErrors.OperatorError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reduced spectral inverses for the sampled unitary path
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


/-- Spectral multiplier on a specified orthonormal basis. -/
def multiplier (e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D)))
    (r : Fin D → ℂ) := ∑ i, r i • rankOne (e i).ofLp

/-- The spectral multiplier has exactly the prescribed
action on the chosen basis, including zero coefficients. -/
theorem multiplier_action (e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D)))
    (r : Fin D → ℂ) : Diagonalizes (multiplier e r) e r := by
  intro j
  rw [multiplier,map_sum]
  simp only [_root_.sum_apply,map_smul,_root_.smul_apply,act_rank,e.inner_eq_ite,
    ite_smul,one_smul,zero_smul,smul_ite,smul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

/-- The supremum of the coefficient norms bounds the
norm of the full complex spectral multiplier. -/
theorem Diagonalizes.matrix_bound (hr : Diagonalizes F e r)
    (hx : 0 ≤ x) (ha : ∀ i, ‖r i‖ ≤ x) : ‖F‖ ≤ x := by
  rw [← act_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ hx
  intro v
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← e.sum_sq_norm_inner_right,mul_pow,← e.sum_sq_norm_inner_right v,Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [hr.coeff,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha i) 2)
    (sq_nonneg _)

/-- The operator norm of a spectral region is at most one. -/
theorem region_contracts (e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D)))
    (J : Finset (Fin D)) : ‖region e J‖ ≤ 1 := by
  have he : Diagonalizes (region e J) e (fun i => if i ∈ J then 1 else 0) := by
    intro i
    rw [region_basis]
    by_cases h : i ∈ J <;> simp [h]
  exact he.matrix_bound zero_le_one (by intro i; split <;> simp)

/-- Resolvent on the orthogonal complement of a single
eigenvalue of a unitary. It annihilates the tracked line. -/
def reduced (e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D)))
    (r : Fin D → ℂ) (i : Fin D) := multiplier e (fun j => (r j-r i)⁻¹)

/-- The inverse gap controls the reduced resolvent even
for an interior eigenvalue. -/
theorem reduced_bound (e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D)))
    (hg : 0 < g) (hs : Separated r {i} g) : ‖reduced e r i‖ ≤ 1/g := by
  apply (multiplier_action _ _).matrix_bound (by positivity)
  intro j
  by_cases hj : j = i
  · simp only [hj,sub_self,_root_.inv_zero,norm_zero]; positivity
  rw [norm_inv,one_div]
  exact inv_anti₀ hg (hs i (Finset.mem_singleton_self _) j (by simpa using hj))

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
