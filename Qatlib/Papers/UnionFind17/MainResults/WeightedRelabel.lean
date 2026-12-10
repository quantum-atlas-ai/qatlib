/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Relabeling work for weighted union

[UnionFind17], §4.2, first counts writes to a flat lookup table when
the smaller cluster is always relabeled. Every changed vertex belongs to
a cluster of at least twice its former size. The proof counts the exact
number of changed labels for an arbitrary sequence of requested unions.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace Qatlib.Papers.UnionFind17.MainResults

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vertices with a given current label. -/
def labelClass (labels : V → V) (representative : V) : Finset V :=
  Finset.univ.filter fun v => labels v = representative

/-- Class membership means that the vertex has the specified label. -/
private theorem mem_label_class (labels : V → V) (v representative : V) :
    v ∈ labelClass labels representative ↔ labels v = representative := by
  simp [labelClass]

/-- Reassign every occurrence of one label to another. -/
def relabel (labels : V → V) (source target : V) (v : V) : V :=
  if labels v = source then target else labels v

omit [Fintype V] in
/-- Relabeling into the same label leaves the table unchanged. -/
private theorem relabel_self (labels : V → V) (a : V) : relabel labels a a = labels := by
  funext v
  by_cases h : labels v = a <;> simp [relabel, h]

/-- The destination class after relabeling is the union of the former two classes. -/
theorem destination_class_relabel (labels : V → V) (a b : V) :
    labelClass (relabel labels a b) b = labelClass labels a ∪ labelClass labels b := by
  ext v
  by_cases h : labels v = a <;> simp [labelClass, relabel, h]

/-- Distinct labels have disjoint classes. -/
private theorem disjoint_label_classes (labels : V → V) {a b : V} (hab : a ≠ b) :
    Disjoint (labelClass labels a) (labelClass labels b) := by
  rw [Finset.disjoint_left]
  intro v ha hb
  exact hab (((mem_label_class labels v a).mp ha).symm.trans ((mem_label_class labels v b).mp hb))

/-- Classes with an unrelated label are unchanged by a relabeling. -/
private theorem other_class_relabel (labels : V → V) {a b c : V}
    (hca : c ≠ a) (hcb : c ≠ b) :
    labelClass (relabel labels a b) c = labelClass labels c := by
  apply Finset.ext
  intro v
  rw [mem_label_class, mem_label_class]
  change ((if labels v = a then b else labels v) = c) ↔ labels v = c
  by_cases h : labels v = a
  · simp [h, Ne.symm hca, Ne.symm hcb]
  · simp [h]

/-- The size of a vertex's new cluster grows by a factor of two if its label changed
and never decreases if its label stayed the same. -/
private theorem weighted_relabel_size (labels : V → V) (a b v : V)
    (hsize : (labelClass labels a).card ≤ (labelClass labels b).card) :
    (labelClass labels (labels v)).card *
        2 ^ (if relabel labels a b v = labels v then (0 : ℕ) else 1) ≤
      (labelClass (relabel labels a b) (relabel labels a b v)).card := by
  by_cases hab : a = b
  · subst b
    simp [relabel_self]
  have merged_card :
      (labelClass (relabel labels a b) b).card =
        (labelClass labels a).card + (labelClass labels b).card := by
    rw [destination_class_relabel, Finset.card_union_of_disjoint (disjoint_label_classes labels hab)]
  by_cases ha : labels v = a
  · have hlabel : relabel labels a b v = b := by simp [relabel, ha]
    rw [ha, hlabel, ite_eq_right (Ne.symm hab), pow_one, merged_card]
    omega
  have hlabel : relabel labels a b v = labels v := by simp [relabel, ha]
  rw [hlabel, ite_eq_left rfl, pow_zero, mul_one]
  by_cases hb : labels v = b
  · rw [hb, merged_card]
    omega
  · rw [other_class_relabel labels ha hb]

/-- A union request relabels the smaller of the two current classes. -/
def weightedUnion (labels : V → V) (u v : V) : V → V :=
  if (labelClass labels (labels u)).card ≤ (labelClass labels (labels v)).card then
    relabel labels (labels u) (labels v)
  else relabel labels (labels v) (labels u)

/-- Count one label write when the union changes a vertex's representative. -/
def labelWrite (before after : V → V) (v : V) : ℕ :=
  if after v = before v then 0 else 1

/-- Each weighted union preserves or doubles the class size according to its write count. -/
theorem weighted_union_size (labels : V → V) (u v w : V) :
    (labelClass labels (labels w)).card *
        2 ^ labelWrite labels (weightedUnion labels u v) w ≤
      (labelClass (weightedUnion labels u v) (weightedUnion labels u v w)).card := by
  unfold weightedUnion
  split
  · exact weighted_relabel_size labels _ _ w ‹_›
  · exact weighted_relabel_size labels _ _ w (Nat.le_of_lt (Nat.lt_of_not_ge ‹_›))

/-- Execute a list of weighted union requests on the label table. -/
def unionSequence : List (V × V) → (V → V) → V → V
  | [], labels => labels
  | (u, v) :: rest, labels => unionSequence rest (weightedUnion labels u v)

/-- Count the label writes to a vertex over the same sequence of union requests. -/
def sequenceWrites : List (V × V) → (V → V) → V → ℕ
  | [], _, _ => 0
  | (u, v) :: rest, labels, w =>
    let next := weightedUnion labels u v
    labelWrite labels next w + sequenceWrites rest next w

/-- A vertex's final cluster contains at least its initial size multiplied by
two to the power of the number of writes to that vertex. -/
theorem class_size_tracks_writes (requests : List (V × V)) (labels : V → V) (v : V) :
    (labelClass labels (labels v)).card * 2 ^ sequenceWrites requests labels v ≤
      (labelClass (unionSequence requests labels) (unionSequence requests labels v)).card := by
  induction requests generalizing labels with
  | nil => simp [unionSequence, sequenceWrites]
  | cons step rest ih =>
    rcases step with ⟨a, b⟩
    simp only [unionSequence, sequenceWrites, pow_add, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (weighted_union_size labels a b v)).trans (ih _)

/-- With singleton initial clusters, each vertex is relabeled at most log base two
of the number of vertices. -/
theorem singleton_vertex_writes_le_log (requests : List (V × V)) (v : V) :
    sequenceWrites requests id v ≤ Nat.log 2 (Fintype.card V) := by
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  have h := class_size_tracks_writes requests id v
  have hclass : labelClass id v = {v} := by
    ext w
    simp [labelClass]
  have hfinal : 2 ^ sequenceWrites requests id v ≤
      (labelClass (unionSequence requests id) (unionSequence requests id v)).card := by
    simpa [hclass] using h
  exact hfinal.trans (Finset.card_le_univ _)

/-- The flat label-table implementation writes at most n log₂ n labels in total. -/
theorem weighted_union_total_writes (requests : List (V × V)) :
    (∑ v, sequenceWrites requests id v) ≤ Fintype.card V * Nat.log 2 (Fintype.card V) := by
  calc
    _ ≤ ∑ _v : V, Nat.log 2 (Fintype.card V) :=
      Finset.sum_le_sum fun v _ => singleton_vertex_writes_le_log requests v
    _ = _ := by simp

end Qatlib.Papers.UnionFind17.MainResults
