/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Cone
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Radius bounds without regularity or a girth assumption

For Eq. (26) of arXiv:1411.4028v1 the breadth of each nonbacktracking
branch is bounded by the maximum degree minus one. Collisions only
decrease the actual number of vertices or edges.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V : Type} [DecidableEq V] {p : ℕ} {u v : V}

namespace Graph

variable {G : SimpleGraph V} [G.LocallyFinite]


variable {D : ℕ}

/-- The size of one half of the full branching tree, including its root.
Use a finite geometric sum to allow D=0 and D=1. -/
def widthSum (D p : ℕ) := ∑ i ∈ Finset.range (p+1), D^i

/-- The case of maximum degree two has no singular denominator. -/
theorem linear_width (p : ℕ) : widthSum 1 p = p+1 := by
  simp [widthSum]

/-- Recursion excluding the incoming edge. -/
theorem width_step (D p : ℕ) : widthSum D (p+1) = D * widthSum D p + 1 := by
  unfold widthSum
  conv_lhs => rw [Finset.sum_range_succ']
  simp only [pow_succ',pow_zero,Finset.mul_sum]

/-- Geometric sum identity for Eq. (26), stated without division. -/
theorem geometric_width (D p : ℕ) : D * widthSum D p + 1 = widthSum D p + D^(p+1) := by
  rw [← width_step]
  exact Finset.sum_range_succ _ _

variable (hd : ∀ x, G.degree x ≤ D+1)

include hd

/-- Omitting the parent leaves at most D children. -/
theorem child_bound (h : G.Adj u v) : (children G u v).card ≤ D := by
  rw [children,Finset.card_erase_of_mem ((G.mem_neighborFinset v u).mpr h.symm),
    SimpleGraph.card_neighborFinset_eq_degree]
  have := hd v
  omega

/-- The full tree upper-bounds the actual branch in any simple graph. -/
theorem branch_bound (h : G.Adj u v) (p : ℕ) :
    (branch G p u v).card ≤ widthSum D p := by
  induction p generalizing u v with
  | zero => simp [branch,widthSum]
  | succ p ih =>
    rw [branch,width_step]
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    refine (Finset.card_biUnion_le).trans ?_
    have hs := Finset.sum_le_sum (s := children G u v)
      (fun w hw => ih (mem_children.mp hw).2)
    rw [Finset.sum_const,smul_eq_mul] at hs
    exact hs.trans (Nat.mul_le_mul_right _ (child_bound hd h))

/-- Equation (26) for the actual number of qubits in an edge cone. -/
theorem radius_bound (h : G.Adj u v) (p : ℕ) :
    (sitesAt G p u v).card ≤ 2 * widthSum D p := by
  rw [sitesAt,two_mul]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add (branch_bound hd h.symm p) (branch_bound hd h p))

end Graph

end Qatlib.Papers.QAOAOrig14.MainResults
