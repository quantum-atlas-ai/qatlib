/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SideCode
public import Qatlib.Papers.LindbladSim16.MainResults.DyadicValue.Operator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Using both promises on sparse support in the Euclidean operator estimate

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder Classical
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists
open Qatlib.Papers.LindbladSim16.MainResults.LocalSlots
open Qatlib.Papers.LindbladSim16.MainResults.Native (sign)
open Padding
variable {D n d b l m : ℕ} {A : Operator D} {γ : ℝ}


namespace TwoSides

/-- Column positions present in one fixed row. -/
def support (A : Operator D) (i : Fin D) := Finset.univ.filter (fun j => A i j ≠ 0)

/-- Cauchy-Schwarz over only the present entries of a row. -/
theorem row_bound {M : ℝ} (hs : Sparse d A) (hb : ∀ i j, ‖A i j‖ ≤ M)
    (x : QState (Fin D)) (i : Fin D) :
    ‖(A *ᵥ x) i‖^2 ≤ d*M^2 * ∑ j ∈ support A i, ‖x j‖^2 := by
  have he : (A *ᵥ x) i = ∑ j ∈ support A i, A i j * x j := by
    rw [Matrix.mulVec,dotProduct,support,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : A i j = 0 <;> simp [h]
  have hr : (∑ j ∈ support A i, ‖A i j‖^2) ≤ d*M^2 := by
    have hd : (support A i).card ≤ d := hs.1 i
    calc
      _ ≤ ∑ _j ∈ support A i, M^2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hb i j) _
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (sq_nonneg _)
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul_of_nonneg_right hr (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- A column index is counted at most d times across all row sums. -/
theorem overlap (hs : Sparse d A) (x : QState (Fin D)) :
    (∑ i, ∑ j ∈ support A i, ‖x j‖^2) ≤ d * ∑ j, ‖x j‖^2 := by
  simp only [support,Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hs.2 j)) (sq_nonneg _)

/-- The row and column estimates jointly yield the correct squared dimension factor. -/
theorem action_bound {M : ℝ} (hs : Sparse d A) (hb : ∀ i j, ‖A i j‖ ≤ M)
    (x : QState (Fin D)) :
    (∑ i, ‖(A *ᵥ x) i‖^2) ≤ (d*M)^2 * ∑ j, ‖x j‖^2 := by
  refine (Finset.sum_le_sum fun i _ => row_bound hs hb x i).trans ?_
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (overlap hs x)
    (by positivity : 0 ≤ d*M^2)).trans_eq (by ring)

end TwoSides

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
