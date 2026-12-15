/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Reversible.ReversibleTree.Transitions
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expanded computation-tree ledgers

[Vihrovs2025ComputationTrees], Theorems 4 and 6. Each transition contributes
one stretched vertex per step. The source weight rule and a marked path
give the squared-time and depth contributions. The reflection circuits and
phase estimation are external.
-/

@[expose] public section

namespace Qatlib.Papers.CompTree25.ExpandedWalk

open Qatlib.Concepts.ReversibleTree.Transitions
open scoped BigOperators

/-- The root is separate from all positive-time stretched vertices. -/
abbrev StretchedVertex {V : Type} (tree : ComputationTree V) :=
  Option (Σ v, Fin (tree.transitionTime v))

/-- Mark only the terminal stretched step of an original marked node.
A marked root can be handled by a direct mark query. -/
def stretchedMark {V : Type} (tree : ComputationTree V) : StretchedVertex tree → Bool
  | none => tree.marked tree.root
  | some ⟨v, t⟩ => (t.val + 1 == tree.transitionTime v) && tree.marked v

/-- A marked stretched vertex is terminal and corresponds to an original leaf. -/
theorem stretched_mark_forces_terminal_leaf {V : Type} (tree : ComputationTree V)
    {v : V} (t : Fin (tree.transitionTime v)) (marked : stretchedMark tree (some ⟨v, t⟩) = true) :
    t.val + 1 = tree.transitionTime v ∧ tree.childCount v = 0 := by
  have conditions : (t.val + 1 == tree.transitionTime v) = true ∧ tree.marked v = true := by
    simpa only [stretchedMark, Bool.and_eq_true] using marked
  exact ⟨beq_iff_eq.mp conditions.1, tree.markedLeaf v conditions.2⟩

/-- The total stretched weight away from the root is the sum of squared
transition times, because each stretched step has the original time as weight. -/
theorem stretched_weight_eq_sum_sq {V : Type} [Fintype V] (tree : ComputationTree V) :
    (∑ v, ∑ _ : Fin (tree.transitionTime v), tree.transitionTime v) =
      ∑ v, tree.transitionTime v ^ 2 := by
  apply Finset.sum_congr rfl
  intro v _
  simp [pow_two]

/-- The marked-path witness has reciprocal weight at each stretched step.
Each positive-duration original transition contributes exactly one. -/
theorem inverse_weight_path_eq_depth (length : Nat) (time : Fin length → Nat)
    (positive : ∀ i, 0 < time i) :
    (∑ i, ∑ _ : Fin (time i), (time i : ℝ)⁻¹) = (length : ℝ) := by
  calc
    _ = ∑ _ : Fin length, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      have nonzero : (time i : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (positive i))
      simp [nsmul_eq_mul, nonzero]
    _ = _ := by simp

/-- Including the inverse root weight gives the positive-witness squared
norm bound used in Theorem 4. -/
theorem marked_path_norm_sq_le (depth length : Nat) (time : Fin length → Nat)
    (positive : ∀ i, 0 < time i) (bounded : length ≤ depth) :
    (depth : ℝ) + (∑ i, ∑ _ : Fin (time i), (time i : ℝ)⁻¹) ≤ 2 * depth := by
  rw [inverse_weight_path_eq_depth length time positive]
  have castBound : (length : ℝ) ≤ depth := Nat.cast_le.mpr bounded
  linarith

/-- Sum of the squares of the doubling blocks from one through `2^last`. -/
def doublingSquareCost : Nat → Nat
  | 0 => 1
  | last + 1 => doublingSquareCost last + (2 ^ (last + 1)) ^ 2

/-- The doubling blocks cost at most twice the last squared duration. -/
theorem doubling_square_cost_le (last : Nat) :
    doublingSquareCost last ≤ 2 * (2 ^ last) ^ 2 := by
  induction last with
  | zero => decide
  | succ last ih =>
    rw [doublingSquareCost, pow_succ (2 : Nat) last]
    nlinarith only [ih]

/-- If the earlier blocks have not completed the transition, the padded
blocks' squared work is bounded in terms of the true time. -/
theorem doubling_cost_le_true_time {last trueTime : Nat} (needed : 2 ^ last ≤ trueTime) :
    doublingSquareCost last ≤ 2 * trueTime ^ 2 :=
  (doubling_square_cost_le last).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left needed _))

end Qatlib.Papers.CompTree25.ExpandedWalk
