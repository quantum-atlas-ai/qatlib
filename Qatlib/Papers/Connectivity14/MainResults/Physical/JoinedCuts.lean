/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.EdgeCuts
public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact vertex and edge connectivity of the one-bridge graph

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

namespace Joined

variable {i j l : Fin m} {p q : Bool} {z : ℂ}

/-- Complete adjacency inside a clique, and precisely one bridge. -/
theorem joined_edge (j : Fin m) (u v : Vertex m) :
    adjacency j u v ≠ 0 ↔
      (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.1 ≠ v.1 ∧ u.2 = j ∧ v.2 = j) := by
  rcases u with ⟨p,i⟩
  rcases v with ⟨q,l⟩
  cases p <;> cases q <;>
    by_cases hl : i = l <;> by_cases hi : i = j <;> by_cases hk : l = j <;>
      simp [adjacency,block,bridge,Matrix.one_apply,hl,hi,hk] <;> grind

/-- Each crossing is available in both directions. -/
theorem joined_reverse (j : Fin m) (u v : Vertex m) (h : adjacency j u v ≠ 0) :
    adjacency j v u ≠ 0 := by
  rw [joined_edge] at h ⊢
  grind

/-- Every cut on the intact graph crosses some edge. -/
theorem intact (j : Fin m) : survives (adjacency j) 1 := by
  intro D hD c hf
  have he : D = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hD)
  subst D
  have hs : ∀ p i, c (p,i) = c (p,j) := by
    intro p i
    by_cases hi : i = j
    · rw [hi]
    exact hf _ _ (by simp) (by simp) ((joined_edge _ _ _).mpr (.inl ⟨rfl,hi⟩))
  have hb : c (false,j) = c (true,j) :=
    hf _ _ (by simp) (by simp) ((joined_edge _ _ _).mpr (.inr ⟨by simp,rfl,rfl⟩))
  have hall : ∀ v, c v = c (true,j) := by
    rintro ⟨p,i⟩
    rw [hs]
    cases p
    · exact hb
    · rfl
  rintro ⟨u,v,_,_,hu,hv⟩
  have := (hall u).trans (hall v).symm
  simp [hu,hv] at this

/-- Deleting one bridge endpoint cuts the graph. -/
theorem vertex_one (hi : i ≠ j) : vertexConnectivity (adjacency j) 1 := by
  refine vertex_cut (D:={(false,j)}) (c:=Prod.fst) (intact j) (by simp) ?_
    ⟨(false,i),(true,i),by simp [hi],by simp,rfl,rfl⟩
  rintro ⟨p,l⟩ ⟨q,k⟩ hu hv h
  rcases (joined_edge _ _ _).mp h with h | h
  · exact h.1
  simp at hu hv h
  cases p <;> cases q <;> grind

/-- Deleting the single bridge also cuts the graph. -/
theorem edge_one (j : Fin m) : edgeConnectivity (adjacency j) 1 := by
  have hn : 2*1 ≤ Fintype.card (Vertex m) := by
    rw [card]
    exact Nat.mul_le_mul_left _ (Nat.zero_lt_of_lt j.isLt)
  have hd : crossing (adjacency j) Prod.fst = {((false,j),(true,j))} := by
    ext ⟨⟨p,i⟩,q,l⟩
    rw [crosses,joined_edge]
    cases p <;> cases q <;> simp
  exact edge_cut (c:=Prod.fst) hn (joined_reverse j) (intact j)
    ⟨(false,j),(true,j),by simp,by simp,rfl,rfl⟩ (by rw [hd]; simp)

end Joined

end Qatlib.Papers.Connectivity14.MainResults.Physical
