/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Relations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A three-dimensional closing algebra with two active inputs
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]


namespace Rotation

/-- The rotation generator in the first and third directions. -/
def A : Matrix (Fin 3) (Fin 3) ℂ := !![0,0,1; 0,0,0; -1,0,0]

/-- The second and third directions give the other input generator. -/
def B : Matrix (Fin 3) (Fin 3) ℂ := !![0,0,0; 0,0,1; 0,-1,0]

/-- The closing rotation in the first two directions. -/
def C : Matrix (Fin 3) (Fin 3) ℂ := !![0,-1,0; 1,0,0; 0,0,0]

/-- The three-element Lie family in basis order. -/
def family : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := ![A,B,C]

/-- Alternating structure coefficients in this basis. -/
def structureRows : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![![![0,0,0],![0,0,1],![0,-1,0]],
    ![![0,0,-1],![0,0,0],![1,0,0]],
    ![![0,1,0],![-1,0,0],![0,0,0]]]

/-- Only the first two rotations are active summands. -/
def active := [A,B]

/-- Each generator of the real algebra is skew-Hermitian. -/
theorem skew (i : Fin 3) : (family i)ᴴ = -family i := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [family,A,B,C,Matrix.conjTranspose_apply]

/-- The skew-Hermitian generators are linearly independent over ℝ. -/
theorem independent : LinearIndependent ℝ family := by
  rw [Fintype.linearIndependent_iff]
  intro a h i
  have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 2) h
  have h2 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 1 2) h
  have h3 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 1 0) h
  norm_num [Fin.sum_univ_succ,family,A,B,C,Complex.real_smul] at h1 h2 h3
  fin_cases i
  · exact h1
  · exact h2
  exact h3

/-- The first bracket produces the missing third generator. -/
theorem comm_AB : pfComm A B = C := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A,B,C,pfComm,Matrix.mul_apply,Fin.sum_univ_succ]

/-- A second bracket with A brings the result back into the active directions. -/
theorem comm_AC : pfComm A C = -B := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A,B,C,pfComm,Matrix.mul_apply,Fin.sum_univ_succ]

/-- The bracket of the second and third generators is the first. -/
theorem comm_BC : pfComm B C = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A,B,C,pfComm,Matrix.mul_apply,Fin.sum_univ_succ]

/-- This is a closed family in the precise sense used for Eq. (1). -/
theorem relations : Relations active family structureRows := by
  have hanti (X Y : Matrix (Fin 3) (Fin 3) ℂ) : pfComm Y X = -pfComm X Y := by
    rw [pfComm,pfComm,neg_sub]
  have hself (X : Matrix (Fin 3) (Fin 3) ℂ) : pfComm X X = 0 := sub_self _
  constructor
  · intro X hx
    simp only [active,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact ⟨0,rfl⟩
    exact ⟨1,rfl⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [family,structureRows,Fin.sum_univ_succ,hanti A B,hanti A C,hanti B C,
      hself,comm_AB,comm_AC,comm_BC]

/-- The exact maximum of the coefficient row sums is one. -/
theorem row_max : rowMax structureRows = 1 := by
  refine le_antisymm (RowBound.rowMax_le ?_) ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [structureRows,Fin.sum_univ_succ]
  simpa [structureRows,Fin.sum_univ_succ] using rowMax_bound structureRows 0 1

end Rotation

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
