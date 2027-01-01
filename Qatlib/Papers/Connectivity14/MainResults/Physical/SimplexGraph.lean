/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexVertex
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Kets
public import Qatlib.Papers.Connectivity14.MainResults.Physical.EdgeCuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The whole truncated simplex and the physical search generator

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

/-- Separate all-ones blocks, with diagonals. -/
def blocks (m : ℕ) : Matrix (Vertex m) (Vertex m) ℂ :=
  Matrix.of fun u v => if u.1 = v.1 then 1 else 0

/-- Exactly one edge between each unordered pair of different cliques. -/
def matching (m : ℕ) : Matrix (Vertex m) (Vertex m) ℂ :=
  Matrix.of fun u v => if v = flip u then 1 else 0

/-- Adjacency of the first-order truncation, without self loops. -/
def adjacency (m : ℕ) := blocks m - 1 + matching m

/-- Hamiltonian (1) at a single marked vertex. -/
def search (u : Vertex m) (γ : ℝ) := (-(γ:ℂ)) • adjacency m - mark u

/-- Hermiticity of the clique summation operator. -/
theorem blocks_hermitian (m : ℕ) : (blocks m).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro u v
  simp [blocks,eq_comm]

/-- Hermiticity of the inter-clique matching. -/
theorem matching_hermitian (m : ℕ) : (matching m).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro u v
  simp only [matching,Matrix.of_apply,apply_ite (star : ℂ → ℂ),star_one,star_zero]
  exact if_congr flip_iff rfl rfl

/-- Unitarity applies at any real rate. -/
theorem hermitian (u : Vertex m) (γ : ℝ) : (search u γ).IsHermitian := by
  have ha := ((blocks_hermitian m).sub Matrix.isHermitian_one).add (matching_hermitian m)
  have hr : IsSelfAdjoint (-(γ:ℂ)) := by simp [IsSelfAdjoint,RCLike.star_def]
  exact (ha.smul hr).sub (mark_hermitian _)

/-- Physical matrix entries are precisely the specified simple edges. -/
theorem entries (u v : Vertex m) :
    adjacency m u v = if (u.1 = v.1 ∧ u ≠ v) ∨ v = flip u then 1 else 0 := by
  by_cases h : u = v
  · subst v
    simp [adjacency,blocks,matching,(flip_self u).symm]
  by_cases he : v = flip u
  · subst v
    simp [adjacency,blocks,matching,(flip_ne u).symm,h]
  simp [adjacency,blocks,matching,h,he]

/-- Ordinary and matching edges are disjoint. -/
theorem edge : adjacency m u v ≠ 0 ↔ (u.1 = v.1 ∧ u ≠ v) ∨ v = flip u := by
  rw [entries]
  split <;> simp_all

/-- The adjacency relation is symmetric. -/
theorem reverse_edge (u v : Vertex m) (h : adjacency m u v ≠ 0) :
    adjacency m v u ≠ 0 := by
  rw [edge,flip_iff] at h
  rw [edge]
  exact h.imp_left (fun a => ⟨a.1.symm,a.2.symm⟩)

/-- No loops, even at the marked vertex. -/
theorem loopless (u : Vertex m) : adjacency m u u = 0 := by
  simp [entries,(flip_self u).symm]

/-- The two arcs between any distinct labels give a physical edge. -/
theorem across (h : j ≠ i) : adjacency m (node h) (node h.symm) ≠ 0 :=
  edge.mpr (.inr rfl)

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
