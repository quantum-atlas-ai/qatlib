/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
# Independent sets in biregular digraphs

Proposition 2.4.12 of [Graph Isomorphism in Quasipolynomial Time](https://arxiv.org/abs/1512.03547v2)
counts all edges leaving an independent vertex set. Every such edge enters its complement.
If every in-degree and out-degree is the same positive integer, the complement must contain at
least as many vertices as the independent set.
-/

open Finset
open scoped BigOperators

namespace Qatlib.Papers.GraphIsoBabai15.MainResults

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of directed edges from an independent set to its complement equals
the sum of the out-degrees of the independent vertices. -/
theorem independent_set_outgoing_count (edge : V → V → Prop) [DecidableRel edge]
    (A : Finset V) (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ edge x y) (d : ℕ)
    (hout : ∀ x, (univ.filter (edge x)).card = d) :
    (∑ x ∈ A, ∑ y ∈ univ \ A, if edge x y then 1 else 0) = A.card * d := by
  calc
    _ = ∑ _x ∈ A, d := by
      apply sum_congr rfl
      intro x hx
      have hset : ((univ \ A).filter (edge x)) = univ.filter (edge x) := by
        ext y
        simp only [mem_filter, mem_sdiff, mem_univ, true_and]
        exact ⟨And.right, fun h => ⟨fun hy => hA x hx y hy h, h⟩⟩
      rw [← card_filter, hset, hout x]
    _ = A.card * d := by simp

/-- In a finite directed graph of constant positive in-degree and out-degree, an
independent vertex set occupies at most half of all vertices. -/
theorem independent_set_card_le_half (edge : V → V → Prop) [DecidableRel edge]
    (A : Finset V) (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ edge x y) (d : ℕ) (hd : 0 < d)
    (hout : ∀ x, (univ.filter (edge x)).card = d)
    (hin : ∀ y, (univ.filter (fun x => edge x y)).card = d) :
    2 * A.card ≤ Fintype.card V := by
  have hcount : A.card * d ≤ (univ \ A).card * d := by
    rw [← independent_set_outgoing_count edge A hA d hout, sum_comm]
    calc
      _ ≤ ∑ y ∈ (univ \ A), d := by
        apply sum_le_sum
        intro y _
        rw [← card_filter, ← hin y]
        exact card_le_card (filter_subset_filter _ (subset_univ A))
      _ = (univ \ A).card * d := by simp
  have hcard := Nat.le_of_mul_le_mul_right hcount hd
  rw [card_sdiff_of_subset (subset_univ A), card_univ] at hcard
  have hle : A.card ≤ Fintype.card V := card_le_univ A
  omega

end Qatlib.Papers.GraphIsoBabai15.MainResults
