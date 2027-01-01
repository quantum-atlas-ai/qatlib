/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.PartNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# All-mesh equal-weight bounds on the original system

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

/-- The original dimension and the same coefficient can be kept for every γ.
For coarse grids the empty sum is already sufficiently accurate. -/
theorem all_mesh (hs : Sparse d A) (hb : ∀ i j, ‖A i j‖ ≤ M) (hg : 0 < γ)
    (hm : 0 ≤ M) :
    ∃ q : ℕ, (q:ℝ) * γ ≤ 3*d^2*M ∧ ∃ U : Fin q → Operator D,
      (∀ j, U j ∈ Matrix.unitaryGroup _ ℂ ∧ Sparse 1 (U j)) ∧
      ‖(∑ j, (γ:ℂ) • U j) - A‖ ≤ d*γ := by
  by_cases h : γ ≤ M
  · obtain ⟨U,hu,he⟩ := equal_weight hs hg (hg.trans_le h) hb
    refine ⟨_,(le_div_iff₀ hg).mp (SparseLists.count_bound d hg h),U,hu,?_⟩
    rw [he,sub_self,norm_zero]
    positivity
  · refine ⟨0,by simp; positivity,Fin.elim0,fun j => Fin.elim0 j,?_⟩
    simp only [Finset.univ_eq_empty,Finset.sum_empty,zero_sub,norm_neg]
    exact (TwoSides.schur hs hm hb).trans
      (mul_le_mul_of_nonneg_left (le_of_not_ge h) (Nat.cast_nonneg _))

/-- Section 5 can also use the two Hermitian components separately. The constant
for the support doubles, and the universal error still scales linearly with d. -/
theorem part_mesh (hs : Sparse d A) (hb : ∀ i j, ‖A i j‖ ≤ M)
    (hg : 0 < γ) (hm : 0 ≤ M) (r : Bool) :
    ∃ q : ℕ, (q:ℝ) * γ ≤ 12*d^2*M ∧ ∃ U : Fin q → Operator D,
      (∀ j, U j ∈ Matrix.unitaryGroup _ ℂ ∧ Sparse 1 (U j)) ∧
      ‖(∑ j, (γ:ℂ) • U j) - (if r then second A else first A)‖ ≤ 2*d*γ := by
  have hp : Sparse (2*d) (if r then second A else first A) := by
    cases r
    · exact (sparse hs).1
    · exact (sparse hs).2
  have he (i j) : ‖(if r then second A else first A) i j‖ ≤ M := by
    cases r
    · exact (entries hb i j).1
    · exact (entries hb i j).2
  obtain ⟨q,hq,U,hu,ha⟩ := all_mesh hp he hg hm
  push_cast at hq ha
  exact ⟨q,hq.trans_eq (by ring),U,hu,ha⟩

end HermitianParts

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
