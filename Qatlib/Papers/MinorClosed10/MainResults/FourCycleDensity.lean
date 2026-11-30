/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.MinorClosed10.MainResults.Model.GraphAndQueryModel
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The dense-input four-cycle branch

[Childs and Kothari, *Quantum query complexity of minor-closed graph
properties*, arXiv:1011.1443v2, Section 4.4](https://arxiv.org/html/1011.1443v2#S4.SS4).
Theorem 4.12 uses a four-cycle extremal threshold to dispose of dense
graphs. A direct double count of common neighbors gives the concrete
threshold `n * (1 + √n) / 2` on the actual finite simple graph.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open Finset SimpleGraph
open Qatlib.Papers.MinorClosed10.MainResults

namespace Qatlib.Papers.MinorClosed10.MainResults

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem square_of_common_neighbors (G : SimpleGraph V)
    {u v x y : V} (huv : u ≠ v) (hxy : x ≠ y)
    (hux : G.Adj u x) (hvx : G.Adj v x) (huy : G.Adj u y) (hvy : G.Adj v y) :
    ContainsSubgraph (cycleGraph 4) G := by
  let f : Fin 4 → V := ![u, x, v, y]
  have hux' := hux.ne
  have hvx' := hvx.ne
  have huy' := huy.ne
  have hvy' := hvy.ne
  have he : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm]
  refine ⟨⟨f, he⟩, ?_⟩
  have hxu := hux.symm
  have hxv := hvx.symm
  have hyu := huy.symm
  have hyv := hvy.symm
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    norm_num [cycleGraph_adj'] at hij <;> simp [f]
  all_goals first
    | assumption
    | exact ((by decide : ¬ (-(2 : Fin 4)).val = 1) hij).elim

private def adjacencyIndicator (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℝ :=
  if G.Adj u v then 1 else 0

private def codegree (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ :=
  (G.neighborFinset u ∩ G.neighborFinset v).card

private theorem codegree_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : ¬ ContainsSubgraph (cycleGraph 4) G) {u v : V} (huv : u ≠ v) :
    codegree G u v ≤ 1 := by
  by_contra h
  obtain ⟨x, y, hx, hy, hxy⟩ := Finset.one_lt_card_iff.mp (Nat.lt_of_not_ge h)
  obtain ⟨hux, hvx⟩ := Finset.mem_inter.mp hx
  obtain ⟨huy, hvy⟩ := Finset.mem_inter.mp hy
  exact hfree (square_of_common_neighbors G huv hxy (by simpa using hux)
    (by simpa using hvx) (by simpa using huy) (by simpa using hvy))

omit [DecidableEq V] in
private theorem sum_adjacencyIndicator (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (∑ v : V, adjacencyIndicator G u v) = (G.degree u : ℝ) := by
  unfold adjacencyIndicator
  have hfilter : univ.filter (G.Adj u) = G.neighborFinset u := by
    ext v
    simp
  rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_neighborFinset_eq_degree]

private theorem codegree_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (codegree G u v : ℝ) = ∑ w : V, adjacencyIndicator G u w * adjacencyIndicator G v w := by
  have hterm (w : V) : adjacencyIndicator G u w * adjacencyIndicator G v w =
      if G.Adj u w ∧ G.Adj v w then 1 else 0 := by
    by_cases hu : G.Adj u w <;> by_cases hv : G.Adj v w <;>
      simp [adjacencyIndicator, hu, hv]
  simp_rw [hterm]
  have hfilter : univ.filter (fun w => G.Adj u w ∧ G.Adj v w) =
      G.neighborFinset u ∩ G.neighborFinset v := by
    ext w
    simp
  rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rfl

private theorem sum_codegrees (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ u : V, ∑ v : V, (codegree G u v : ℝ)) = ∑ w : V, (G.degree w : ℝ) ^ 2 := by
  simp_rw [codegree_eq_sum]
  calc
    _ = ∑ u : V, ∑ w : V, ∑ v : V, adjacencyIndicator G u w * adjacencyIndicator G v w := by
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_comm
    _ = ∑ w : V, ∑ u : V, ∑ v : V, adjacencyIndicator G u w * adjacencyIndicator G v w :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w _
      have hsym (u : V) : adjacencyIndicator G u w = adjacencyIndicator G w u := by
        unfold adjacencyIndicator
        by_cases h : G.Adj u w
        · rw [ite_eq_left h, ite_eq_left h.symm]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]
      simp_rw [hsym, ← Finset.mul_sum, ← Finset.sum_mul, sum_adjacencyIndicator, pow_two]

private theorem degree_sq_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : ¬ ContainsSubgraph (cycleGraph 4) G) :
    (∑ w : V, (G.degree w : ℝ) ^ 2) ≤ (∑ w : V, (G.degree w : ℝ)) +
      (Fintype.card V : ℝ) ^ 2 := by
  rw [← sum_codegrees]
  calc
    _ ≤ ∑ u : V, ∑ v : V, ((if u = v then (G.degree u : ℝ) else 0) + 1) := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro v _
      by_cases huv : u = v
      · subst v
        simp [codegree]
      · have h := codegree_le_one G hfree huv
        simpa only [ite_eq_right huv, zero_add, Nat.cast_le_one] using h
    _ = _ := by
      simp [Finset.sum_add_distrib, nsmul_eq_mul, pow_two]

/-- A four-cycle-free graph has at most `n(1 + √n)/2` edges. The proof
uses the actual common-neighbor double count and the degree sum. -/
theorem card_edges_le_of_C4_free (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : ¬ ContainsSubgraph (cycleGraph 4) G) :
    (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) *
      (1 + Real.sqrt (Fintype.card V : ℝ)) / 2 := by
  let n : ℝ := Fintype.card V
  let e : ℝ := G.edgeFinset.card
  have hn : 0 ≤ n := by positivity
  have hdegree : (∑ v : V, (G.degree v : ℝ)) = 2 * e := by
    unfold e
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hcs : (∑ v : V, (G.degree v : ℝ)) ^ 2 ≤
      n * ∑ v : V, (G.degree v : ℝ) ^ 2 := by
    simpa [n] using sq_sum_le_card_mul_sum_sq
      (s := (univ : Finset V)) (f := fun v => (G.degree v : ℝ))
  have hbound : (2 * e) ^ 2 ≤ n * (2 * e + n ^ 2) := by
    rw [← hdegree]
    exact hcs.trans (mul_le_mul_of_nonneg_left (degree_sq_le G hfree) hn)
  change e ≤ n * (1 + Real.sqrt n) / 2
  by_contra h
  have hlt : n * Real.sqrt n < 2 * e - n := by
    have := lt_of_not_ge h
    nlinarith
  have hnonneg : 0 ≤ n * Real.sqrt n := by positivity
  have hsquare := mul_self_lt_mul_self hnonneg hlt
  have hroot : (n * Real.sqrt n) * (n * Real.sqrt n) = n * n ^ 2 := by
    calc
      _ = n ^ 2 * (Real.sqrt n * Real.sqrt n) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hn, mul_comm]
  rw [hroot] at hsquare
  nlinarith [mul_nonneg hn (hnonneg.trans hlt.le)]

/-- The dense-input acceptance condition used in Theorem 4.12
produces an actual injective four-cycle subgraph. -/
theorem contains_C4_of_dense (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : (Fintype.card V : ℝ) * (1 + Real.sqrt (Fintype.card V : ℝ)) / 2 <
      (G.edgeFinset.card : ℝ)) : ContainsSubgraph (cycleGraph 4) G := by
  by_contra hfree
  exact (not_lt_of_ge (card_edges_le_of_C4_free G hfree)) h

end Qatlib.Papers.MinorClosed10.MainResults
