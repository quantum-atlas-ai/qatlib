/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SparseTri15.SparseTriangle

set_option warningAsError true

open Qatlib.Papers.SparseTri15
open Qatlib.Foundations.GraphQuery.TriangleModels

example {n : ℕ} {W : Type} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (state : Edge n × Bool × W) : edgeQuery G (edgeQuery G state) = state :=
  edge_query_involutive G state

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : Fin n → ℝ) (t : ℝ)
    (ht : 0 ≤ t) (ha : ∀ v, |a v - (G.degree v : ℝ)| ≤ t / 100) :
    ((highVertices a t).card : ℝ) * (9 / 10 * t) ≤ 2 * (G.edgeFinset.card : ℝ) :=
  high_card_mul_cutoff_le G _ _ fun v hv => (high_low_degree_bounds G a t ht ha v).1 hv

example (n overhead queries : ℝ) (hn : 1 ≤ n) (ho : 0 ≤ overhead)
    (hqueries : queries ≤ overhead * ((denseExponents 2).map (fun e => n ^ e)).sum) :
    queries ≤ overhead * (denseExponents 2).length * n ^ (5 / 4 : ℝ) := by
  apply queries_le_of_exponent_bounds n overhead queries _ _ hn ho hqueries
  intro e he
  have h := dense_exponents_le 2 (by norm_num) le_rfl e he
  norm_num at h ⊢
  exact h
