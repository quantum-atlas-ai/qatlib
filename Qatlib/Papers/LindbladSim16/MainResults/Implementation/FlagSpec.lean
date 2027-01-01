/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.FlagSparse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Padded Lindblad data and the exact size from Equation (12)

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists
variable {D d m q : ℕ} {A B : Operator D} {u t ε : ℝ}


namespace Padding

/-- Scale time by a factor u and only then add the unused identity sector. -/
def raised (S : Spec D m) (u : ℝ) : Spec (2*D) m where
  ham := pad ((u : ℂ) • S.ham)
  hermitian := by
    rw [IsHermitian,pad_adjoint,conjTranspose_smul,S.hermitian.eq]
    simp
  jump j := pad ((Real.sqrt u : ℂ) • S.jump j)

/-- The zero entries of a scaled matrix include all those of the original. -/
theorem scalar (z : ℂ) (h : Sparse d A) : Sparse d (z • A) := by
  constructor
  · intro i
    refine (Finset.card_le_card ?_).trans (h.1 i)
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun he => ?_⟩
    exact (Finset.mem_filter.mp hj).2 (by simp [he])
  · intro j
    refine (Finset.card_le_card ?_).trans (h.2 j)
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun he => ?_⟩
    exact (Finset.mem_filter.mp hi).2 (by simp [he])

/-- Raising even zero jumps keeps both sparse orientations and all original labels. -/
theorem promised (hd : 0 < d) {S : Spec D m} (h : Promised d S) (u : ℝ) :
    Promised d (raised S u) :=
  ⟨sparse hd (scalar _ h.1), fun j => sparse hd (scalar _ (h.2 j))⟩

/-- Every norm is at least one, with no promise on nonzero data. -/
theorem floors (hD : 0 < D) (S : Spec D m) (u : ℝ) : Floors (raised S u) := by
  constructor
  · rw [raised,pad_norm hD]
    exact le_max_right _ _
  · intro j
    rw [raised,pad_norm hD]
    exact le_max_right _ _

/-- Exact size, including the contribution of every inactive row. -/
theorem size (hD : 0 < D) (S : Spec D m) (hu : 0 ≤ u) :
    (raised S u).size = max (u * ‖S.ham‖) 1 + ∑ j, max (u * ‖S.jump j‖^2) 1 := by
  simp only [Euler.Spec.size,raised,pad_norm hD,norm_smul,Complex.norm_of_nonneg hu,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (Real.sqrt u * ‖S.jump i‖)^2 = u * ‖S.jump i‖^2 := by
    rw [mul_pow,Real.sq_sqrt hu]
  rw [← h]
  rcases le_total (Real.sqrt u * ‖S.jump i‖) 1 with h' | h'
  · rw [max_eq_right h',one_pow,max_eq_right ((sq_le_one_iff₀ (by positivity)).mpr h')]
  · rw [max_eq_left h',max_eq_left (one_le_pow₀ h')]

end Padding

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
