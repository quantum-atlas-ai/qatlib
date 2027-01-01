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
# The exact spectral region dimension factor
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


/-- Restricting a matrix to m selected orthonormal columns
costs at most √m times the largest selected column norm. -/
theorem column_action (hc : 0 ≤ x) (h : ∀ i ∈ J, ‖act A (e i)‖ ≤ x)
    (v : EuclideanSpace ℂ ι) :
    ‖act (A * region e J) v‖ ≤ (Real.sqrt J.card * x) * ‖v‖ := by
  rw [act_mul,region_action,map_sum]
  refine (norm_sum_le _ _).trans ?_
  simp only [map_smul,norm_smul]
  calc
    _ ≤ ∑ i ∈ J, ‖⟪e i,v⟫_ℂ‖ * x :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (norm_nonneg _))
    _ ≤ _ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have h₁ : (∑ i ∈ J, ‖⟪e i,v⟫_ℂ‖^2) ≤ ‖v‖^2 := by
        rw [← e.sum_sq_norm_inner_right]
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
      refine (Finset.sum_mul_sq_le_sq_mul_sq J (fun i => ‖⟪e i,v⟫_ℂ‖) (fun _ => x)).trans ?_
      rw [Finset.sum_const,nsmul_eq_mul,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
      exact (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (J.card:ℝ)*x^2)).trans_eq
        (by ring)

/-- The dimension factor is the square root of the selected
rank, independent of the total Hilbert-space dimension. -/
theorem columns (hc : 0 ≤ x) (h : ∀ i ∈ J, ‖act A (e i)‖ ≤ x) :
    ‖A * region e J‖ ≤ Real.sqrt J.card * x := by
  rw [← act_norm]
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (column_action hc h)

/-- The bound in squared form is linear in the region size. -/
theorem columns_sq (hc : 0 ≤ x) (h : ∀ i ∈ J, ‖act A (e i)‖ ≤ x) :
    ‖A * region e J‖^2 ≤ (J.card:ℝ)*x^2 := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (columns hc h) 2).trans_eq
    (by rw [mul_pow,Real.sq_sqrt (by positivity)])

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
