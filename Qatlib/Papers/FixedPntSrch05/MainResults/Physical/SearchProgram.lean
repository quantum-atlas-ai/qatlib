/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.QueryLower
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.DeferredLaw
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.FixedSchedule
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Database
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The balanced deferred search is a program in the lower-bound model

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
An independent bound for the query model used here. The cited lower bound in
reference [6] of v1 is attributed separately by the authors.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}
variable [DecidableEq I] {u v : Finset I → ℂ}

namespace Degree

open Deferred
variable [Fintype I]

/-- Full basis for the balanced search with q stored outcomes. -/
abbrev Space (I : Type) (q : ℕ) := Flags q × (Bool × I)

/-- An oracle labels the complement of T as marked. -/
def marking (T : Finset I) (i : I) := decide (i ∉ T)

/-- The data item returned, ignoring all the work bits. -/
def item (x : Space I q) := x.2.2

/-- A single input address controls whether the all-marked permutation
or the identity supplies the current column. -/
def access (I : Type) [DecidableEq I] (i : Fin q) : Instruction I (Space I q) :=
  .probe item 1 (probe (flags q) i (select (fun _ => true)))

omit [Fintype I] in
/-- Membership of the address alone suffices to select the exact gate. -/
theorem access_action (T : Finset I) (i : Fin q) :
    gate T (access I i) = probe (flags q) i (select (marking T)) := by
  ext x y
  rcases y with ⟨w,a,j⟩
  by_cases h : j ∈ T <;>
    simp [access,gate,item,probe,permMatrix,move,select,marking,h,Matrix.one_apply]

/-- The prepared joint input is fixed before the unmarked set is supplied. -/
def inputState (I : Type) [Fintype I] := joint (coin (1/2)) (Uniform I)

/-- The circuit alternates one paid probe with one fixed block reflection. -/
def program (I : Type) [DecidableEq I] [Fintype I] :
    List (Fin q) → List (Instruction I (Space I q))
  | [] => []
  | i :: t => access I i :: .free (reflectIf (flags q) i (inputState I)) :: program I t

/-- The program uses exactly one paid instruction per scheduled step. -/
theorem program_cost (l : List (Fin q)) : cost (program I l) = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [program,cost,access,fee,ih,List.length_cons]; omega

/-- Action of a counted program on an arbitrary prepared vector. -/
theorem run_list (T : Finset I) (l : List (Fin q)) (U : Matrix (Space I q) (Space I q) ℂ)
    (v : QState (Space I q)) :
    execute T (program I l) (U *ᵥ v) =
      l.foldl (Deferred.append (flags q) (select (marking T)) (inputState I)) U *ᵥ v := by
  induction l generalizing U with
  | nil => rfl
  | cons i l ih =>
    rw [program,execute,execute,access_action,List.foldl_cons,Deferred.append]
    rw [gate,mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc,ih]

/-- Specialization to the q calls used in the finite upper bound. -/
theorem run_search (T : Finset I) (q : ℕ) (v : QState (Space I q)) :
    execute T (program I (schedule q q)) v =
      circuit (flags q) (select (marking T)) (inputState I) q *ᵥ v := by
  have h := run_list T (schedule q q) 1 v
  rw [one_mulVec,counted] at h
  exact h

end Degree

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
