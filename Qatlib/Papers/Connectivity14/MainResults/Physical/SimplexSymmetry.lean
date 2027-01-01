/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Vertex transitivity and mark-independent labeling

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

namespace Simplex

variable {i j l o p q : Label m} {u v w z : Vertex m}

/-- Apply a label permutation to both entries of an ordered pair. -/
def rename (e : Equiv.Perm (Label m)) (u : Vertex m) : Vertex m :=
  ⟨e u.1,e u.2.val,e.injective.ne u.2.property⟩

/-- The induced automorphism of vertices. -/
def action (e : Equiv.Perm (Label m)) : Equiv.Perm (Vertex m) where
  toFun := rename e
  invFun := rename e.symm
  left_inv _ := same.mpr ⟨e.symm_apply_apply _,e.symm_apply_apply _⟩
  right_inv _ := same.mpr ⟨e.apply_symm_apply _,e.apply_symm_apply _⟩

/-- Simultaneous relabeling commutes with the matching. -/
theorem compatible (e : Equiv.Perm (Label m)) (u : Vertex m) :
    action e (flip u) = flip (action e u) := rfl

/-- Automorphisms preserve every adjacency entry. -/
theorem invariant (e : Equiv.Perm (Label m)) (u v : Vertex m) :
    adjacency m (action e u) (action e v) = adjacency m u v := by
  have hs : (action e u).1 = (action e v).1 ↔ u.1 = v.1 := e.injective.eq_iff
  rw [entries,entries,← compatible]
  simp only [hs,ne_eq,EmbeddingLike.apply_eq_iff_eq]

/-- Every ordered pair can be mapped to any other by first aligning
the clique labels, then aligning the destination labels. -/
theorem relabel (u v : Vertex m) : ∃ e : Equiv.Perm (Label m), action e u = v := by
  let σ := Equiv.swap u.1 v.1
  have he : σ u.1 = v.1 := Equiv.swap_apply_left _ _
  have hd : σ u.2.val ≠ v.1 := he ▸ σ.injective.ne u.2.property
  let τ := Equiv.swap (σ u.2.val) v.2.val
  have hp : τ v.1 = v.1 := Equiv.swap_apply_of_ne_of_ne hd.symm v.2.property.symm
  refine ⟨σ.trans τ,same.mpr ⟨?_,?_⟩⟩
  · exact (congrArg τ he).trans hp
  · exact Equiv.swap_apply_left _ _

/-- Vertex transitivity for the physical graph. -/
theorem transitive (u v : Vertex m) :
    ∃ e : Equiv.Perm (Vertex m), e u = v ∧
      ∀ z w, adjacency m (e z) (e w) = adjacency m z w := by
  obtain ⟨e,h⟩ := relabel u v
  exact ⟨action e,h,invariant e⟩

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
