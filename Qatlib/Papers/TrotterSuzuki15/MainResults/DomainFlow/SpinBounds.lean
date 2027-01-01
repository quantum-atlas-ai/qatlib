/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.SpinLie
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Structure rows and norm bounds independent of the magnetic representation dimension
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Spin


/-- The two active terms and their one closing direction. -/
def family (N : ℕ) : Fin 3 → SpinOp N := ![first N,second N,third N]

/-- The active skew summands in the source order. -/
def active (N : ℕ) := [first N,second N]

/-- All three scaled spin directions are skew-Hermitian. -/
theorem skew (N : ℕ) (j : Fin 3) : (family N j)ᴴ = -family N j := by
  have he : (magnetic N)ᴴ = magnetic N := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [magnetic]
    simp [magnetic,Matrix.diagonal_apply_ne _ h,Matrix.diagonal_apply_ne _ (Ne.symm h)]
  fin_cases j
  · change (first N)ᴴ = -first N
    simp [first,Matrix.conjTranspose_smul,add_comm,neg_div]
  · change (second N)ᴴ = -second N
    simp [second,Matrix.conjTranspose_smul,← smul_neg,neg_sub]
  change (third N)ᴴ = -third N
  simp [third,Matrix.conjTranspose_smul,he]

/-- The standard spin matrices realize the three signed rows
used for the three-dimensional rotation algebra. -/
theorem relations (N : ℕ) : Relations (active N) (family N) Rotation.structureRows := by
  have hanti (X Y : SpinOp N) : pfComm Y X = -pfComm X Y := by
    rw [pfComm,pfComm,neg_sub]
  have hself (X : SpinOp N) : pfComm X X = 0 := sub_self _
  constructor
  · intro X hx
    simp only [active,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact ⟨0,rfl⟩
    exact ⟨1,rfl⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [family,Rotation.structureRows,Fin.sum_univ_succ,
      hanti (first N) (second N),hanti (first N) (third N),hanti (second N) (third N),
      hself,first_second,first_third,second_third]

/-- The common height bound is linear in twice the spin. -/
theorem component_norm (N : ℕ) (j : Fin 3) : ‖family N j‖ ≤ (N:ℝ)+1 := by
  have h₁ := lowering_norm N
  have h₂ : ‖(lowering N)ᴴ‖ ≤ (N:ℝ)+1 := by
    rwa [← Matrix.star_eq_conjTranspose,norm_star]
  fin_cases j
  · change ‖first N‖ ≤ _
    rw [first,norm_smul,norm_div,norm_neg,Complex.norm_I]
    norm_num
    linarith [norm_add_le (lowering N) (lowering N)ᴴ]
  · change ‖second N‖ ≤ _
    rw [second,norm_smul,norm_div]
    norm_num
    linarith [norm_sub_le (lowering N) (lowering N)ᴴ]
  change ‖third N‖ ≤ _
  rw [third,norm_smul,norm_neg,Complex.norm_I,one_mul,magnetic,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hi : (i.val:ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hh : ((i.val:ℂ)-(N:ℂ)/2) = (((i.val:ℝ)-(N:ℝ)/2:ℝ):ℂ) := by push_cast; rfl
  rw [hh,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr (by constructor <;>
    linarith [Nat.cast_nonneg (α := ℝ) i.val,Nat.cast_nonneg (α := ℝ) N])

/-- The two summands of the target evolution are skew. -/
theorem active_skew (N : ℕ) : ∀ X ∈ active N, Xᴴ = -X := by
  intro X hx
  simp only [active,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact skew N 0
  exact skew N 1

end Spin

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
