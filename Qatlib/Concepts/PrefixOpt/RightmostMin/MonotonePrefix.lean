/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-!
# Monotonicity of rightmost prefix minimizers

When each increment is monotone in the threshold, the largest minimizing prefix length is
antitone. The finite budget and tie-breaking rule are explicit assumptions on the selected sequence.
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

namespace Qatlib.Concepts.PrefixOpt.RightmostMin

open scoped BigOperators

/-- The objective of a threshold at a given prefix length. -/
noncomputable def prefixCost (inc : ℕ → ℕ → ℝ) (threshold length : ℕ) : ℝ :=
  ∑ i ∈ Finset.range length, inc threshold i

/-- The rightmost prefix minimizer is antitone in the threshold for convex row costs. -/
theorem rightmost_prefix_antitone (inc : ℕ → ℕ → ℝ) (B : ℕ) (p : ℕ → ℕ)
    (inc_mono : ∀ i, Monotone (fun k => inc k i))
    (feasible : ∀ k, p k ≤ B)
    (optimal : ∀ k s, s ≤ B → prefixCost inc k (p k) ≤ prefixCost inc k s)
    (rightmost : ∀ k s, s ≤ B →
      prefixCost inc k s = prefixCost inc k (p k) → s ≤ p k) :
    Antitone p := by
  intro k l hkl
  by_contra! h
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h.le
  have hmono : (∑ i ∈ Finset.range d, inc k (p k + i)) ≤
      ∑ i ∈ Finset.range d, inc l (p k + i) :=
    Finset.sum_le_sum fun i _ => inc_mono (p k + i) hkl
  have hl := optimal l (p k) (feasible k)
  rw [hd] at hl
  simp only [prefixCost, Finset.sum_range_add] at hl
  have hk := optimal k (p l) (feasible l)
  have heq : prefixCost inc k (p l) = prefixCost inc k (p k) := by
    apply le_antisymm _ hk
    rw [hd]
    simp only [prefixCost, Finset.sum_range_add]
    linarith
  exact (Nat.not_le_of_gt h) (rightmost k (p l) (feasible l) heq)

/-- The selected prefix sequence minimizes the sum among all antitone feasible choices. -/
theorem antitone_choice_minimizes (inc : ℕ → ℕ → ℝ) (B M : ℕ) (p s : ℕ → ℕ)
    (inc_mono : ∀ i, Monotone (fun k => inc k i))
    (feasible : ∀ k, p k ≤ B)
    (optimal : ∀ k j, j ≤ B → prefixCost inc k (p k) ≤ prefixCost inc k j)
    (rightmost : ∀ k j, j ≤ B →
      prefixCost inc k j = prefixCost inc k (p k) → j ≤ p k)
    (competitor : ∀ k, s k ≤ B) :
    Antitone p ∧
      (∑ k ∈ Finset.range M, prefixCost inc k (p k)) ≤
        ∑ k ∈ Finset.range M, prefixCost inc k (s k) :=
  ⟨rightmost_prefix_antitone inc B p inc_mono feasible optimal rightmost,
    Finset.sum_le_sum fun k _ => optimal k (s k) (competitor k)⟩

end Qatlib.Concepts.PrefixOpt.RightmostMin
