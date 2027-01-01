/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.EntryNorm
public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.FlagSpec
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The Hermitian and skew components in the sparse input argument

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder Classical
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists
variable {D d m : ℕ} {A B C : Operator D} {M γ : ℝ}


namespace HermitianParts

/-- Hermitian real part of an arbitrary jump operator. -/
def first (A : Operator D) := (1/2:ℂ) • (A + Aᴴ)

/-- Hermitian imaginary part, with the factor of i outside the component. -/
def second (A : Operator D) := (-Complex.I/2) • (A - Aᴴ)

/-- Both pieces are Hermitian and their indicated linear combination is the input. -/
theorem split (A : Operator D) :
    (first A).IsHermitian ∧ (second A).IsHermitian ∧
      first A + Complex.I • second A = A := by
  refine ⟨?_,?_,?_⟩
  · rw [IsHermitian,first,conjTranspose_smul,conjTranspose_add,conjTranspose_conjTranspose,
      add_comm Aᴴ]
    norm_num
  · rw [IsHermitian,second,conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,
      show Aᴴ - A = -(A - Aᴴ) by abel,smul_neg,←neg_smul]
    norm_num [Complex.star_def]
    rw [neg_div,neg_smul]
  · rw [first,second,smul_smul,
      show Complex.I * (-Complex.I / 2) = 1/2 by
        rw [←mul_div_assoc,mul_neg,Complex.I_mul_I,neg_neg]]
    module

/-- Transposition exchanges the two support promises. -/
theorem transpose (hs : Sparse d A) : Sparse d Aᴴ := by
  constructor
  · intro j
    simpa [Matrix.conjTranspose_apply] using hs.2 j
  · intro i
    simpa [Matrix.conjTranspose_apply] using hs.1 i

/-- A union of two supports has at most twice the original number of entries per line. -/
theorem union (ha : Sparse d A) (hb : Sparse d B)
    (hz : ∀ i j, A i j = 0 → B i j = 0 → C i j = 0) : Sparse (2*d) C := by
  rw [two_mul]
  constructor
  · intro i
    refine (Finset.card_le_card ?_).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (ha.1 i) (hb.1 i)))
    intro j hj
    by_cases h : A i j = 0
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun b =>
        (Finset.mem_filter.mp hj).2 (hz i j h b)⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  · intro j
    refine (Finset.card_le_card ?_).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (ha.2 j) (hb.2 j)))
    intro i hi
    by_cases h : A i j = 0
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun b =>
        (Finset.mem_filter.mp hi).2 (hz i j h b)⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

/-- No assumption of symmetry in the sparsity pattern is made. -/
theorem sparse (h : Sparse d A) :
    Sparse (2*d) (first A) ∧ Sparse (2*d) (second A) := by
  constructor
  · exact union h (transpose h) fun i j ha hb => by
      rw [first,Matrix.smul_apply,Matrix.add_apply,ha,hb,add_zero,smul_zero]
  · exact union h (transpose h) fun i j ha hb => by
      rw [second,Matrix.smul_apply,Matrix.sub_apply,ha,hb,sub_self,smul_zero]

end HermitianParts

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
