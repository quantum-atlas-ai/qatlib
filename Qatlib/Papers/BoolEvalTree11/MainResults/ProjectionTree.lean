/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BoolEvalTree11.MainResults.Models
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# A projection in the direct Boolean function model

Definition 2.1 permits the first-child projection. Its root is accessible
with one fixed leaf query, and conditioning on the root fixes that leaf.
This exhibits the scope of the conditional lower bound in Appendix B.
-/

set_option autoImplicit false

namespace Qatlib.Papers.BoolEvalTree11.MainResults

open Qatlib.Papers.BoolEvalTree11.MainResults.Models

/-- The binary first-child projection. -/
def projection (x : Fin 2 → Bool) : Bool := x 0

/-- A one-row direct span program with nonzero target first column and zero second column. -/
def projectionSp : DirectSpanProgram 2 where
  C := 1
  hC := by decide
  v := fun _ j => if j = 0 then 1 else 0
  flip := fun _ => false

/-- The projection is direct under Definition 2.1. -/
theorem projection_direct : projectionSp.Represents projection := by
  intro x
  constructor
  · intro hx
    refine ⟨fun j => if j = 0 then 1 else 0, ?_, ?_⟩
    · intro j hj
      by_cases h : j = 0
      · subst j
        simp [DirectSpanProgram.chi, projectionSp, projection] at hj hx
        simp [hx] at hj
      · simp [h]
    · intro i
      have hi : i = projectionSp.target :=
        @Subsingleton.elim (Fin 1) inferInstance i projectionSp.target
      simp [projectionSp, hi]
  · rintro ⟨coef, active, sum⟩
    by_cases hx : x 0
    · exact hx
    · have hzero : coef 0 = 0 := active 0 (by simp [DirectSpanProgram.chi, projectionSp, hx])
      have heq := sum projectionSp.target
      simp [projectionSp, hzero] at heq

/-- Addresses from the root to one leaf in a complete binary tree. -/
def LeafPath : ℕ → Type
  | 0 => Unit
  | n + 1 => Fin 2 × LeafPath n

/-- The address obtained by choosing the first child at every node. -/
def leftmost : (n : ℕ) → LeafPath n
  | 0 => ()
  | n + 1 => (0, leftmost n)

/-- A leaf assignment on a complete binary tree of depth `n`. -/
abbrev Leaves (n : ℕ) := LeafPath n → Bool

/-- The recursive binary projection value of a complete tree of depth `n`. -/
def projectionVal : (n : ℕ) → Leaves n → Bool
  | 0, leaf => leaf ()
  | n + 1, leaf => projection (fun j => projectionVal n (fun path => leaf (j, path)))

/-- Querying the all-left leaf once returns the root for every input assignment. -/
theorem projection_one_query (n : ℕ) (leaf : Leaves n) :
    projectionVal n leaf = leaf (leftmost n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change projectionVal n (fun path => leaf (0, path)) = leaf (0, leftmost n)
      exact ih (fun path => leaf (0, path))

/-- A fixed root fixes one leaf on every supported input, so that leaf cannot have a fair marginal. -/
theorem projection_root_fixes_leaf (n : ℕ) (r : Bool) (S : Set (Leaves n))
    (h : ∀ leaf ∈ S, projectionVal n leaf = r) :
    ∀ leaf ∈ S, leaf (leftmost n) = r := by
  intro leaf hLeaf
  rw [← projection_one_query n leaf]
  exact h leaf hLeaf

end Qatlib.Papers.BoolEvalTree11.MainResults
