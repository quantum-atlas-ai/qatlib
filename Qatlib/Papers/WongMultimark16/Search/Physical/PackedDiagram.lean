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
# Figure 6b with a full clique and one extra mark on a shared bridge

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


namespace PackedDiagram

/-- Clique heights, owners, widths, reversed colors and marked colors,
in the paper's order a, b, c, d, e, f, g. -/
def data (m : ℕ) : Diagram 3 7 where
  height := ![1,1,m-1]
  owner := ![0,0,1,1,2,2,2]
  width := ![1,m-1,1,m-1,1,1,m-2]
  mate := ![2,4,0,5,1,3,6]
  red := {0,1,2}

/-- Classes of the clique labels, combining exchangeable cliques. -/
def grouping : Fin 3 → Fin 3 := ![0,1,2]

/-- The ordered row and destination types specify every physical color. -/
def table : Fin 3 → Fin 3 → Fin 7 :=
  ![![0,0,1],
    ![2,3,3],
    ![4,5,6]]

/-- All row multiplicities and the reversal map are certified on the
endpoint types. Diagonal entries for singleton types are unused. -/
theorem valid (hm : 3 ≤ m) :
    Matches (data m) (populations m 2) grouping table := by
  have hw : populations m 2 = ![1,1,m-1] := by
    funext t
    fin_cases t <;> norm_num [populations,Fin.ext_iff]
  rw [hw]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro g
    simp [grouping,data,Fin.sum_univ_succ]
  · intro t g
    fin_cases t <;> simp [Fin.sum_univ_succ,Diagram.line,data,table,grouping,
      Nat.cast_sub (by omega : 2 ≤ m),
        Nat.cast_sub (by omega : 1 ≤ m)]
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
theorem realize (e : Fin 2 ↪ Label m) (hm : 3 ≤ m) :
    Realized (data m) (grouping ∘ special e) (paint (special e) table) :=
  (valid hm).realize (special_counts e)

/-- Full reduction on the displayed 7-dimensional physical subspace. -/
theorem reduction (e : Fin 2 ↪ Label m) (hm : 3 ≤ m) :
    Reduction (data m) (paint (special e) table) :=
  (realize e hm).reduction

end PackedDiagram

end Qatlib.Papers.WongMultimark16.Search.Physical
