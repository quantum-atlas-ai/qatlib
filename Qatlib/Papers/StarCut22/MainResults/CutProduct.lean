/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Discrete.Access.GraphQuery.CoherentCutOracle
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Adjacency responses from disjoint cut rectangles

[StarCut22], Lemma 4.11 and Remark 4.12, use the adjacency product
masked to the complement of a Boolean shore. A subset sum of that
response is one disjoint rectangle weight. Binary digit shores let a
coherent rectangle schedule evaluate any finite binary-weighted sum.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Qatlib.Concepts.GraphQuery.CoherentCutOracle

namespace Qatlib.Papers.StarCut22.MainResults

variable {V : Type*} [DecidableEq V]

/-- One row of the adjacency response to the shore indicator. -/
def adjacencyResponse (g : WeightedGraph V) (s : Finset V) (v : V) : ℕ :=
  ∑ u ∈ s, g.weight v u

/-- The adjacency product masked to vertices outside the queried shore. -/
def cutProduct (g : WeightedGraph V) (s : Finset V) (v : V) : ℕ :=
  if v ∈ s then 0 else adjacencyResponse g s v

/-- Select the outside-shore vertices whose input has a nonzero low binary digit. -/
def lowDigitShore [Fintype V] (s : Finset V) (digits : V → ℕ) : Finset V :=
  Finset.univ.filter fun v => v ∉ s ∧ digits v % 2 = 1

/-- The outside digit shore is disjoint from the original shore. -/
theorem disjoint_low_digit_shore [Fintype V] (s : Finset V) (digits : V → ℕ) :
    Disjoint s (lowDigitShore s digits) := by
  apply Finset.disjoint_left.mpr
  intro v hv hs
  exact (Finset.mem_filter.mp hs).2.1 hv

/-- The dot product of a natural input vector with the masked adjacency response. -/
def cutProductDot [Fintype V] (g : WeightedGraph V) (s : Finset V) (values : V → ℕ) : ℕ :=
  ∑ v, values v * cutProduct g s v

/-- The rectangle against the low binary digit shore is the dot product for that digit. -/
theorem low_digit_rectangle [Fintype V] (g : WeightedGraph V) (s : Finset V) (digits : V → ℕ) :
    crossWeight g s (lowDigitShore s digits) = cutProductDot g s (fun v => digits v % 2) := by
  rw [cross_weight_comm]
  unfold crossWeight lowDigitShore cutProductDot
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : v ∈ s
  · simp [cutProduct, h]
  · have hbit : digits v % 2 = 0 ∨ digits v % 2 = 1 := by omega
    rcases hbit with hbit | hbit <;> simp [cutProduct, h, hbit, adjacencyResponse]

/-- Removing the low binary digit gives a recursive rectangle evaluation of the dot product. -/
theorem cut_product_dot_low_digit [Fintype V] (g : WeightedGraph V) (s : Finset V)
    (digits : V → ℕ) :
    cutProductDot g s digits =
      crossWeight g s (lowDigitShore s digits) +
        2 * cutProductDot g s (fun v => digits v / 2) := by
  rw [low_digit_rectangle]
  unfold cutProductDot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  calc
    digits v * cutProduct g s v =
        (digits v % 2 + 2 * (digits v / 2)) * cutProduct g s v := by
      rw [Nat.mod_add_div]
    _ = _ := by ring

/-- In the graph model of Lemma 4.11, each masked coordinate is at most the number
of vertices in the input shore. -/
theorem cut_product_le_card_shore (g : WeightedGraph V) (s : Finset V)
    (hsimple : ∀ u v, g.weight u v ≤ 1) (v : V) :
    cutProduct g s v ≤ s.card := by
  by_cases h : v ∈ s
  · simp [cutProduct, h]
  · rw [cutProduct, ite_eq_right h]
    calc
      adjacencyResponse g s v ≤ ∑ _u ∈ s, (1 : ℕ) :=
        Finset.sum_le_sum fun u _ => hsimple v u
      _ = s.card := by simp

/-- For a simple graph, the complete adjacency-vector response to the all-one vector
lists the vertex degrees. The singleton cut gives the same degree. -/
theorem adjacency_all_eq_singleton_cut [Fintype V] (g : WeightedGraph V) (v : V) :
    adjacencyResponse g Finset.univ v = cutValue g {v} := by
  simp only [cutValue, crossWeight, adjacencyResponse, Finset.sum_singleton]
  symm
  apply Finset.sum_subset Finset.sdiff_subset
  intro w _ hw
  have h : w = v := by
    by_contra hne
    exact hw (by simp [hne])
  simpa only [h] using g.loopless v

end Qatlib.Papers.StarCut22.MainResults
