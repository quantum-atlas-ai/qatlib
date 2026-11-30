/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Matrix.Basic

/-!
# Adjacency products from finite association relations

For each relation label the adjacency matrix records the incidence of that
label on ordered pairs. An unused label gives the zero matrix. Intermediate
vertices give the entries of matrix products, and classwise constant
counts give expansions in the relation adjacency matrices. Pair reversal
gives the transpose rule. These identities supply the incidence-matrix
calculation behind product closure in
[Childs2010], §8.2 ([arXiv](https://arxiv.org/pdf/0810.0312v3#page=18)).
The product identities use each ordered pair of labels separately.
Commutativity, primitive idempotents, and simultaneous spectral
decomposition of an association scheme require further arguments.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Qatlib.Foundations.AssocScheme

/-- Labels of ordered pairs, with the diagonal and reversal relations. -/
structure AssociationRelations (V C : Type*) where
  /-- The relation class of an ordered pair. -/
  label : V → V → C
  /-- The diagonal relation class. -/
  diagonal : C
  /-- Reversing ordered pairs permutes relation classes. -/
  reverseClass : C ≃ C
  /-- A pair has diagonal label precisely for equal vertices. -/
  diagonal_iff : ∀ u v, label u v = diagonal ↔ u = v
  /-- Pair reversal acts on labels by the reversal permutation. -/
  reverse_label : ∀ u v, reverseClass (label u v) = label v u

variable {V C K : Type*} [DecidableEq C] [Semiring K]

/-- The incidence matrix of one relation class. -/
def relationAdjacency (relations : AssociationRelations V C) (i : C) : Matrix V V K :=
  Matrix.of fun u v => if relations.label u v = i then 1 else 0

/-- The diagonal class has identity adjacency matrix. -/
theorem relationAdjacency_diagonal [DecidableEq V] (relations : AssociationRelations V C) :
    relationAdjacency (K := K) relations relations.diagonal = 1 := by
  ext u v
  simp [relationAdjacency, Matrix.one_apply, relations.diagonal_iff]

/-- Transpose sends the adjacency matrix to the reversed class. -/
theorem relationAdjacency_transpose (relations : AssociationRelations V C) (i : C) :
    (relationAdjacency (K := K) relations i)ᵀ =
      relationAdjacency relations (relations.reverseClass.symm i) := by
  ext u v
  have h : relations.label v u = i ↔ relations.label u v = relations.reverseClass.symm i := by
    rw [← relations.reverse_label u v]
    exact (relations.reverseClass.eq_symm_apply).symm
  simp [relationAdjacency, h]

variable [Fintype V]

/-- Count intermediate vertices realizing the two specified relations in order. -/
def relationIntersectionCount (relations : AssociationRelations V C) (i j : C) (u v : V) : ℕ :=
  (Finset.univ.filter fun w => relations.label u w = i ∧ relations.label w v = j).card

/-- A matrix product entry counts the actual intermediate vertices. -/
theorem relationAdjacency_mul_apply (relations : AssociationRelations V C) (i j : C) (u v : V) :
    (relationAdjacency (K := K) relations i * relationAdjacency relations j : Matrix V V K) u v =
      (relationIntersectionCount relations i j u v : K) := by
  rw [Matrix.mul_apply]
  unfold relationIntersectionCount
  calc
    _ = ∑ _w ∈ Finset.univ.filter (fun w => relations.label u w = i ∧ relations.label w v = j),
        (1 : K) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hi : relations.label u w = i <;>
        by_cases hj : relations.label w v = j <;> simp [relationAdjacency, hi, hj]
    _ = _ := by simp

/-- Classwise constant counts expand a product as a sum of scaled relation adjacency matrices. -/
theorem relationAdjacency_mul_expansion [Fintype C] (relations : AssociationRelations V C)
    (i j : C) (counts : C → ℕ)
    (hcounts : ∀ u v, relationIntersectionCount relations i j u v = counts (relations.label u v)) :
    relationAdjacency (K := K) relations i * relationAdjacency relations j =
      ∑ k, (counts k : K) • relationAdjacency relations k := by
  ext u v
  rw [relationAdjacency_mul_apply, hcounts]
  simp [Matrix.sum_apply, relationAdjacency, mul_ite, eq_comm]

/-- If each class occurs and the counts are classwise constant, choose a representative
of each class to obtain the coefficients of the adjacency matrix expansion. -/
theorem exists_relationAdjacency_mul_expansion [Fintype C]
    (relations : AssociationRelations V C) (i j : C)
    (hcover : ∀ k, ∃ uv : V × V, relations.label uv.1 uv.2 = k)
    (hconst : ∀ u v u' v', relations.label u v = relations.label u' v' →
      relationIntersectionCount relations i j u v = relationIntersectionCount relations i j u' v') :
    ∃ counts : C → ℕ,
      relationAdjacency (K := K) relations i * relationAdjacency relations j =
        ∑ k, (counts k : K) • relationAdjacency relations k := by
  classical
  choose uv huv using hcover
  refine ⟨fun k => relationIntersectionCount relations i j (uv k).1 (uv k).2, ?_⟩
  apply relationAdjacency_mul_expansion
  intro u v
  exact hconst u v _ _ (huv (relations.label u v)).symm

end Qatlib.Foundations.AssocScheme
