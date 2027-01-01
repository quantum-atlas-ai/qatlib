/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.StarTypes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Figure 4a with k marks in one clique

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


namespace SameClique

/-- Clique heights, owners, widths, reversed colors and marked colors,
in the paper's order a, b, c, d, e, f, g, h. -/
def data (m k : ℕ) : Diagram 3 8 where
  height := ![1,k,m-k]
  owner := ![0,0,1,1,2,2,2,1]
  width := ![k,m-k,1,m-k,1,k,m-k-1,k-1]
  mate := ![2,4,0,5,1,3,6,7]
  red := {0}

/-- Classes of the clique labels, combining exchangeable cliques. -/
def grouping : Fin 3 → Fin 3 := ![0,1,2]

/-- The ordered row and destination types specify every physical color. -/
def table : Fin 3 → Fin 3 → Fin 8 :=
  ![![1,0,1],
    ![2,7,3],
    ![4,5,6]]

/-- All row multiplicities and the reversal map are certified on the
endpoint types. Diagonal entries for singleton types are unused. -/
theorem valid (hk : 2 ≤ k) (hm : k+2 ≤ m) :
    Matches (data m k) ![1,k,m-k] grouping table := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro g
    simp [grouping,data,Fin.sum_univ_succ]
  · intro t g
    fin_cases t <;> simp [Fin.sum_univ_succ,Diagram.line,data,table,grouping,
      Nat.cast_sub (by omega : 1 ≤ m-k),
        Nat.cast_sub (by omega : 1 ≤ k)]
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

/-- The eight normalized classes for k marks in the chosen clique. -/
theorem realize {P : Finset (Label m)} (hi : i ∉ P) (hp : P.card = k)
    (hk : 2 ≤ k) (hm : k+2 ≤ m) :
    Realized (data m k) (grouping ∘ distinction i P) (paint (distinction i P) table) :=
  (valid hk hm).realize (distinction_counts hi hp)

end SameClique

end Qatlib.Papers.WongMultimark16.Search.Physical
