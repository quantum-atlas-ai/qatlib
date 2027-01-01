/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.PairChart
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A distinguished row and an arbitrary set of destination cliques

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


/-- For Figure 4a the anchor, its k destinations, and all other labels. -/
def distinction (i : Label m) (P : Finset (Label m)) (j : Label m) : Fin 3 :=
  if j = i then 0 else if j ∈ P then 1 else 2

/-- Interpreting a nonzero destination class. -/
theorem destination {P : Finset (Label m)} (hi : i ∉ P) (j : Label m) :
    distinction i P j = 1 ↔ j ∈ P := by
  by_cases he : j = i
  · subst j
    simp [distinction,hi]
  by_cases hj : j ∈ P <;> simp [distinction,he,hj]

/-- The independent type counts for the same-clique extension. -/
theorem distinction_counts {P : Finset (Label m)} (hi : i ∉ P) (hk : P.card = k) :
    Counts (distinction i P) ![1,k,m-k] := by
  intro c
  fin_cases c
  · have ht : Finset.univ.filter (fun j => distinction i P j = 0) = {i} := by
      ext j
      by_cases he : j = i <;> by_cases hj : j ∈ P <;> simp [distinction,he,hj]
    change (Finset.univ.filter fun j => distinction i P j = 0).card = 1
    rw [ht,Finset.card_singleton]
  · have ht : Finset.univ.filter (fun j => distinction i P j = 1) = P := by
      ext j
      simp [destination hi]
    change (Finset.univ.filter fun j => distinction i P j = 1).card = k
    rw [ht,hk]
  · have ht : Finset.univ.filter (fun j => distinction i P j = 2) = (insert i P)ᶜ := by
      ext j
      rw [Finset.mem_filter,Finset.mem_compl,Finset.mem_insert]
      by_cases he : j = i <;> by_cases hj : j ∈ P <;> simp [distinction,he,hj]
    change (Finset.univ.filter fun j => distinction i P j = 2).card = m-k
    rw [ht,Finset.card_compl,Finset.card_insert_of_notMem hi,hk]
    simp [Label]

end Qatlib.Papers.WongMultimark16.Search.Physical
