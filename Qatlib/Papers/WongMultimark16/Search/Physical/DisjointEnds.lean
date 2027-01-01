/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Special
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Figure 4d with four distinct endpoints

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m n s d k : ℕ} {i : Label m} {u v : Vertex m} {γ : ℝ}


namespace DisjointEnds

/-- Clique heights, owners, widths, reversed colors and marked colors,
in the paper's order a, b, c, d, e, f, g, h, i, j, k. -/
def data (m : ℕ) : Diagram 3 11 where
  height := ![2,2,m-3]
  owner := ![0,0,1,1,2,2,2,1,0,0,1]
  width := ![1,m-3,1,m-3,2,2,m-4,1,1,1,1]
  mate := ![2,4,0,5,1,3,6,7,8,10,9]
  red := {0}

/-- Classes of the clique labels, combining exchangeable cliques. -/
def grouping : Fin 5 → Fin 3 := ![0,0,1,1,2]

/-- The ordered row and destination types specify every physical color. -/
def table : Fin 5 → Fin 5 → Fin 11 :=
  ![![8,8,0,9,1],
    ![8,8,9,0,1],
    ![2,10,7,7,3],
    ![10,2,7,7,3],
    ![4,4,5,5,6]]

/-- All row multiplicities and the reversal map are certified on the
endpoint types. Diagonal entries for singleton types are unused. -/
theorem valid (hm : 5 ≤ m) :
    Matches (data m) (populations m 4) grouping table := by
  have hw : populations m 4 = ![1,1,1,1,m-3] := by
    funext t
    fin_cases t <;> norm_num [populations,Fin.ext_iff]
  rw [hw]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro g
    simp [grouping,data,Fin.sum_univ_succ]
    ring
  · intro t g
    fin_cases t <;> simp [Fin.sum_univ_succ,Diagram.line,data,table,grouping,
      Nat.cast_sub (by omega : 4 ≤ m),
        Nat.cast_sub (by omega : 3 ≤ m)]
    all_goals ring
  · simp only [data]
    decide
  · simp only [data]
    decide
  · intro t
    fin_cases t <;> simp [data,table]
  · intro c
    unfold Diagram.size
    apply Nat.mul_pos <;> fin_cases c <;> simp [data] <;> omega

/-- Every injection of the distinguished labels yields the same color diagram. -/
theorem realize (e : Fin 4 ↪ Label m) (hm : 5 ≤ m) :
    Realized (data m) (grouping ∘ special e) (paint (special e) table) :=
  (valid hm).realize (special_counts e)

/-- Full reduction on the displayed 11-dimensional physical subspace. -/
theorem reduction (e : Fin 4 ↪ Label m) (hm : 5 ≤ m) :
    Reduction (data m) (paint (special e) table) :=
  (realize e hm).reduction

end DisjointEnds

end Qatlib.Papers.WongMultimark16.Search.Physical
