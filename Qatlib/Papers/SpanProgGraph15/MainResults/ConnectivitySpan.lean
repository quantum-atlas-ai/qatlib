/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpanProgGraph15.MainResults.SourceSpanPrograms
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

/-!
# Positive witnesses for the connectivity span program

[Arins2015], Section 4, Algorithm 2, detects whether a graph is connected by
the span program `P₂` whose vectors are
`Qatlib.Papers.SpanProgGraph15.MainResults.connTarget`, `connFree`, `connEdge`
and whose available vectors span `connSpan`.

This module proves the positive direction of its correctness: if every vertex
is reachable from the paper's vertex `1`, the target vector lies in the span
of the available vectors, so `P₂` returns `1` on every connected graph.

* `connDiff_mem_span` is the telescoping identity behind the `s`-`t`
  connectivity subroutine quoted in [Arins2015], Section 4: along any walk from
  `a` to `b`, the edge vectors of one block sum to `|a_k⟩ − |b_k⟩`, so that
  difference lies in the span.
* `connTarget_eq_sum_free_sub` writes the target block by block as
  `|0_k⟩ = free_k − (|1_k⟩ − |k_k⟩)`.
* `connTarget_mem_span_of_connected` adds the two descriptions.

The graph is a `SimpleGraph (Fin n)` with `n ≥ 1` and the paper's vertex `i`
is `Fin.succ i` in `Fin (n + 1)`; the paper's block index `k ∈ [2..n]` is
`k : Fin (n - 1)`, standing for the vertex `connKIdx n k`.

Not covered: the negative direction for disconnected graphs, the witness-size
bounds of Eqs. (4)-(6), and the span-program evaluation as a query algorithm.
-/

set_option autoImplicit false

open scoped BigOperators
open Finset

namespace Qatlib.Papers.SpanProgGraph15.MainResults

open Qatlib.Papers.SpanProgGraph15.MainResults

noncomputable section

/-- The paper's vertex `1` (Section 4), i.e. `0 : Fin n`, for `n ≥ 1`. -/
def connZero (n : ℕ) (hn : 1 ≤ n) : Fin n := ⟨0, by omega⟩

/-- Every available edge vector of `P₂` lies in the span of the available
vectors. -/
theorem connEdge_mem_span {n : ℕ} {hn : 1 ≤ n} {G : SimpleGraph (Fin n)}
    {k : Fin (n - 1)} {u v : Fin n} (h : G.Adj u v) :
    connEdge n k u v ∈ connSpan n hn G :=
  connGenVec_mem_span (n := n) (hn := hn) (G := G) (i := Sum.inr (k, u, v)) h

/-- Telescoping identity ([Arins2015], Section 4): along any walk from `a` to
`b`, the difference `|a_k⟩ − |b_k⟩` of block `k` is a sum of edge vectors of
that walk, hence lies in the span of the available vectors. The proof recurses
on the walk: the empty walk gives the zero vector, and a walk starting with the
edge `a — v` adds the edge vector `|a_k⟩ − |v_k⟩` to the difference for the
remaining walk from `v` to `b`. -/
theorem connDiff_mem_span {n : ℕ} {hn : 1 ≤ n} {G : SimpleGraph (Fin n)} {k : Fin (n - 1)} :
    ∀ (a b : Fin n) (_w : G.Walk a b),
      connBasisVec n (Fin.succ a) k - connBasisVec n (Fin.succ b) k ∈ connSpan n hn G
  | a, _, .nil => by
      have h0 : connBasisVec n (Fin.succ a) k - connBasisVec n (Fin.succ a) k =
          (0 : ConnBasis n → ℂ) := sub_self _
      rw [h0]
      exact Submodule.zero_mem (connSpan n hn G)
  | a, b, .cons (v := v) h w => by
      have ih : connBasisVec n (Fin.succ v) k - connBasisVec n (Fin.succ b) k ∈ connSpan n hn G :=
        connDiff_mem_span v b w
      have hstep : connBasisVec n (Fin.succ a) k - connBasisVec n (Fin.succ b) k =
          (connBasisVec n (Fin.succ a) k - connBasisVec n (Fin.succ v) k) + connEdge n k v b := by
        unfold connEdge
        abel
      rw [hstep]
      refine Submodule.add_mem (connSpan n hn G) ?_ ih
      have he := connEdge_mem_span (n := n) (hn := hn) (G := G) (k := k) h
      have hsub : connBasisVec n (Fin.succ a) k - connBasisVec n (Fin.succ v) k = connEdge n k a v := by
        unfold connEdge
        abel
      rw [hsub]
      exact he

/-- Block-wise identity ([Arins2015], Section 4): `|0_k⟩ = free_k − (|1_k⟩ − |k_k⟩)`,
where the paper's vertex `1` is `connOne` and the block `k` belongs to the
vertex `connK`. -/
theorem connBasisVec_zero_eq_free_sub {n : ℕ} (hn : 1 ≤ n) (k : Fin (n - 1)) :
    connFree n hn k - (connBasisVec n (connOne n hn) k -
        connBasisVec n (connK n k) k) = connBasisVec n 0 k := by
  funext x
  obtain ⟨v, j⟩ := x
  simp only [connFree, connBasisVec, connOne, connK, Pi.sub_apply, Pi.add_apply, Pi.single_apply]
  by_cases hj : j = k
  · subst hj
    by_cases hv : v = (0 : Fin (n + 1))
    · subst hv
      simp
    · simp [hv]
  · simp [hj]

/-- The target of `P₂` as a sum of free vectors minus walk differences
([Arins2015], Section 4): `|t⟩ = Σ_k (free_k − (|1_k⟩ − |k_k⟩))`. By
`connDiff_mem_span`, each difference is a sum of edge vectors of a walk from
vertex `1` to the vertex of block `k`. -/
theorem connTarget_eq_sum_free_sub {n : ℕ} (hn : 1 ≤ n) :
    connTarget n = ∑ k : Fin (n - 1),
      (connFree n hn k - (connBasisVec n (connOne n hn) k -
        connBasisVec n (connK n k) k)) := by
  rw [show connTarget n = ∑ k : Fin (n - 1), connBasisVec n 0 k from ?_]
  · exact Finset.sum_congr rfl fun k _ => by rw [connBasisVec_zero_eq_free_sub hn k]
  · funext x
    obtain ⟨v, j⟩ := x
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp only [connTarget, connBasisVec, Pi.single_apply]
      by_cases hv : v = (0 : Fin (n + 1))
      · subst hv
        simp
      · simp [hv]
    · intro k _ hkj
      simp only [connBasisVec, Pi.single_apply]
      simp [Ne.symm hkj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj

/-- `P₂` returns `1` on connected graphs ([Arins2015], Section 4): if every
vertex is reachable from the paper's vertex `1`, the target lies in the span of
the available vectors. Each block contributes its free vector, which is always
available, minus a difference that is a sum of the edge vectors of a walk from
vertex `1` to the vertex of that block. -/
theorem connTarget_mem_span_of_connected {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : ∀ v : Fin n, G.Reachable (connZero n hn) v) : connTarget n ∈ connSpan n hn G := by
  rw [connTarget_eq_sum_free_sub hn]
  refine Submodule.sum_mem _ fun k _ => ?_
  exact Submodule.sub_mem _
    (connGenVec_mem_span (n := n) (hn := hn) (G := G) (i := Sum.inl k) trivial)
    (connDiff_mem_span (hn := hn) (k := k) (connZero n hn) (connKIdx n k)
      (Classical.choice (hG (connKIdx n k))))

end
end Qatlib.Papers.SpanProgGraph15.MainResults
