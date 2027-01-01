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
# Figure 4e with a directed chain of length two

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


namespace Chain

/-- Clique heights, owners, widths, reversed colors and marked colors,
in the paper's order a, b, c, d, e, f, g, h, i, j, k, l, m. -/
def data (m : ℕ) : Diagram 4 13 where
  height := ![1,1,1,m-2]
  owner := ![0,0,1,1,3,2,2,1,0,2,3,3,3]
  width := ![1,m-2,1,1,1,1,m-2,m-2,1,1,1,1,m-3]
  mate := ![2,4,0,5,1,3,10,11,9,8,6,7,12]
  red := {0,3}

/-- Classes of the clique labels, combining exchangeable cliques. -/
def grouping : Fin 4 → Fin 4 := ![0,1,2,3]

/-- The ordered row and destination types specify every physical color. -/
def table : Fin 4 → Fin 4 → Fin 13 :=
  ![![1,0,8,1],
    ![2,2,3,7],
    ![9,5,6,6],
    ![4,11,10,12]]

/-- All row multiplicities and the reversal map are certified on the
endpoint types. Diagonal entries for singleton types are unused. -/
theorem valid (hm : 4 ≤ m) :
    Matches (data m) (populations m 3) grouping table := by
  have hw : populations m 3 = ![1,1,1,m-2] := by
    funext t
    fin_cases t <;> norm_num [populations,Fin.ext_iff]
  rw [hw]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro g
    simp [grouping,data,Fin.sum_univ_succ]
  · intro t g
    fin_cases t <;> simp [Fin.sum_univ_succ,Diagram.line,data,table,grouping,
      Nat.cast_sub (by omega : 3 ≤ m),
        Nat.cast_sub (by omega : 2 ≤ m)]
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
theorem realize (e : Fin 3 ↪ Label m) (hm : 4 ≤ m) :
    Realized (data m) (grouping ∘ special e) (paint (special e) table) :=
  (valid hm).realize (special_counts e)

/-- Full reduction on the displayed 13-dimensional physical subspace. -/
theorem reduction (e : Fin 3 ↪ Label m) (hm : 4 ≤ m) :
    Reduction (data m) (paint (special e) table) :=
  (realize e hm).reduction

end Chain

end Qatlib.Papers.WongMultimark16.Search.Physical
