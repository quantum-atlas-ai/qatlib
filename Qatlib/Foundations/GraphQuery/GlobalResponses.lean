/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Global weighted-graph query responses

An indicator query to a weighted adjacency matrix returns one real sum per vertex.
The restricted response suppresses coordinates inside the queried shore. The master
response reduces those sums to their support. A cross query sums a disjoint rectangle,
and a bipartite independent set (BIS) query detects whether its weight is positive.
These are pointwise response functions for [AuzaLee21], Sections 4–5.
-/

open scoped BigOperators

namespace Qatlib.Foundations.GraphQuery.GlobalResponses

/-- A finite undirected graph with nonnegative real weights and no self-loops. -/
structure WeightedGraph (V : Type*) where
  weight : V → V → ℝ
  nonneg : ∀ u v, 0 ≤ weight u v
  symm : ∀ u v, weight u v = weight v u
  loopless : ∀ v, weight v v = 0

/-- A pair of shores admissible for a cross or BIS query. -/
structure DisjointShores (V : Type*) where
  left : Finset V
  right : Finset V
  disjoint : Disjoint left right

variable {V : Type*} [DecidableEq V]

/-- Adjacency matrix-vector multiplication on the indicator of `S`. -/
noncomputable def matvec (G : WeightedGraph V) (S : Finset V) (i : V) : ℝ :=
  ∑ j ∈ S, G.weight i j

/-- The matrix-vector product masked to the complement of `S`. -/
noncomputable def restrictedMatvec (G : WeightedGraph V) (S : Finset V) (i : V) : ℝ :=
  if i ∈ S then 0 else matvec G S i

/-- The master model reports the positive coordinates of the masked product. -/
def Master (G : WeightedGraph V) (S : Finset V) (i : V) : Prop :=
  0 < restrictedMatvec G S i

/-- OR access to a support string specified by a predicate. -/
def OrResponse (x : V → Prop) (S : Finset V) : Prop :=
  ∃ i ∈ S, x i

/-- Rectangular weight sum, defined algebraically for arbitrary shores. -/
noncomputable def rectangle (G : WeightedGraph V) (R S : Finset V) : ℝ :=
  ∑ i ∈ R, matvec G S i

/-- Cross-query response for a pair of disjoint shores. -/
noncomputable def cross (G : WeightedGraph V) (q : DisjointShores V) : ℝ :=
  rectangle G q.left q.right

/-- BIS response for the same disjoint-shore input. -/
def Bis (G : WeightedGraph V) (q : DisjointShores V) : Prop :=
  0 < cross G q

/-- The weight across the partition induced by the queried shore. -/
noncomputable def cut [Fintype V] (G : WeightedGraph V) (S : Finset V) : ℝ :=
  rectangle G S Sᶜ

omit [DecidableEq V] in
/-- Entrywise nonnegativity implies nonnegativity of every matrix-vector coordinate. -/
theorem matvec_nonneg (G : WeightedGraph V) (S : Finset V) (i : V) :
    0 ≤ matvec G S i :=
  Finset.sum_nonneg fun j _ => G.nonneg i j

omit [DecidableEq V] in
/-- Proposition 2 of [AuzaLee21]: thresholding after summation equals Boolean OR. -/
theorem matvec_pos_iff_or (G : WeightedGraph V) (S : Finset V) (i : V) :
    0 < matvec G S i ↔ OrResponse (fun j => 0 < G.weight i j) S :=
  Finset.sum_pos_iff_of_nonneg (fun j _ => G.nonneg i j)

/-- A master coordinate is positive precisely for a row outside the shore with a neighbor inside. -/
theorem master_iff (G : WeightedGraph V) (S : Finset V) (i : V) :
    Master G S i ↔ i ∉ S ∧ OrResponse (fun j => 0 < G.weight i j) S := by
  by_cases hi : i ∈ S
  · simp [Master, restrictedMatvec, hi]
  · simp [Master, restrictedMatvec, hi, matvec_pos_iff_or]

/-- The mask `R \ S` is disjoint from `S`, so each subset query gives a legal BIS input. -/
def maskedShores (R S : Finset V) : DisjointShores V :=
  ⟨R \ S, S, Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp hi).2 hj⟩

/-- The subset sum of the restricted product is exactly one masked cross response. -/
theorem sum_restricted_eq_cross (G : WeightedGraph V) (R S : Finset V) :
    ∑ i ∈ R, restrictedMatvec G S i = cross G (maskedShores R S) := by
  classical
  change ∑ i ∈ R, restrictedMatvec G S i = ∑ i ∈ R \ S, matvec G S i
  rw [← Finset.filter_notMem_eq_sdiff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [restrictedMatvec, hi]

omit [DecidableEq V] in
/-- The sum of a rectangular block is unchanged on transposing a symmetric adjacency matrix. -/
theorem rectangle_comm (G : WeightedGraph V) (R S : Finset V) :
    rectangle G R S = rectangle G S R := by
  unfold rectangle matvec
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => G.symm i j

/-- A rectangle splits over a disjoint union of column shores. -/
theorem rectangle_union_right (G : WeightedGraph V) (R S T : Finset V)
    (h : Disjoint S T) : rectangle G R (S ∪ T) = rectangle G R S + rectangle G R T := by
  unfold rectangle matvec
  simp only [Finset.sum_union h, Finset.sum_add_distrib]

end Qatlib.Foundations.GraphQuery.GlobalResponses
