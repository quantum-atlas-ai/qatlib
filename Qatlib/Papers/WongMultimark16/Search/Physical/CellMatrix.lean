/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Coordinates
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The normalized matrix entries from row counts and reversal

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
variable {D : Diagram s d} {r : Label m → Fin s} {f : Vertex m → Fin d}


/-- Rank-one clique blocks on the normalized color basis. -/
def Diagram.block (D : Diagram s d) (c j : Fin d) : ℂ :=
  if D.owner c = D.owner j then
    (Real.sqrt (D.width c):ℂ) * Real.sqrt (D.width j) else 0

/-- Normalized adjacency in the displayed color order. The diagonal
subtraction removes self-loops and the last term is the matching. -/
def Diagram.matrix (D : Diagram s d) : Matrix (Fin d) (Fin d) ℂ :=
  fun c j => D.block c j - (if c = j then 1 else 0) + (if D.mate c = j then 1 else 0)

/-- The reduced Hamiltonian includes the oracle on every double-circled color. -/
def Diagram.reduced (D : Diagram s d) (γ : ℝ) :=
  (-(γ:ℂ)) • D.matrix - oracle D.red

/-- Scaling separates the number of cliques from their common color width. -/
theorem Diagram.factor (D : Diagram s d) (c : Fin d) :
    D.scale c =
      (Real.sqrt (D.height (D.owner c)):ℂ)⁻¹ * (Real.sqrt (D.width c):ℂ)⁻¹ := by
  rw [Diagram.scale,Diagram.mass,Diagram.size,Nat.cast_mul,Real.sqrt_mul (by positivity),
    Complex.ofReal_mul,mul_inv]

/-- Transferring a within-clique row sum into normalized coordinates
produces the product of the two square roots. -/
theorem Realized.block_entry (h : Realized D r f) (c j : Fin d) :
    (D.line (D.owner c) j:ℂ) * D.scale j = D.scale c * D.block c j := by
  by_cases he : D.owner c = D.owner j
  · have h₁ : 0 < (D.width c:ℝ) := by exact_mod_cast h.width_pos c
    have h₂ : 0 < (D.width j:ℝ) := by exact_mod_cast h.width_pos j
    have hs : (Real.sqrt (D.width j):ℂ)^2 = D.width j := by
      exact_mod_cast Real.sq_sqrt h₂.le
    rw [Diagram.line,ite_eq_left he,Diagram.block,ite_eq_left he,
      Diagram.factor,Diagram.factor,he]
    conv_lhs => lhs; rw [← hs]
    have hc : (Real.sqrt (D.width c):ℂ) ≠ 0 := by positivity
    have hj : (Real.sqrt (D.width j):ℂ) ≠ 0 := by positivity
    field_simp
  · simp [Diagram.line,Diagram.block,he]

/-- Summing from a given vertex over its physical clique. -/
theorem Realized.block_row (h : Realized D r f) (x : EuclideanSpace ℂ (Fin d))
    (v : Vertex m) :
    Simplex.row (D.embed f x).ofLp v.1 =
      D.scale (f v) * ∑ j, D.block (f v) j * x j := by
  have he := (h.2.1 v.1).sum (fun c => D.scale c * x c)
  simp only [Simplex.row,Diagram.embed_at]
  rw [he,h.2.2.1 v,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_assoc,h.block_entry,mul_assoc]

/-- Matrix-vector product for the complete normalized adjacency. -/
theorem Diagram.matrix_apply (D : Diagram s d) (x : EuclideanSpace ℂ (Fin d)) (c : Fin d) :
    op D.matrix x c = (∑ j, D.block c j * x j) - x c + x (D.mate c) := by
  rw [at_vertex,mulVec,dotProduct]
  simp [Diagram.matrix,add_mul,sub_mul,ite_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]

/-- The adjacency preserves the entire displayed subspace. -/
theorem Realized.adjacency (h : Realized D r f) (x : EuclideanSpace ℂ (Fin d)) :
    op (Simplex.adjacency m) (D.embed f x) = D.embed f (op D.matrix x) := by
  ext1 v
  rw [at_state,h.block_row,Diagram.embed_at,Diagram.embed_at,Diagram.embed_at,
    h.2.2.2.1,Diagram.matrix_apply]
  have hm : D.scale (D.mate (f v)) = D.scale (f v) := by
    rw [Diagram.scale,Diagram.mass,h.mate_size]
    rfl
  rw [hm]
  ring

end Qatlib.Papers.WongMultimark16.Search.Physical
