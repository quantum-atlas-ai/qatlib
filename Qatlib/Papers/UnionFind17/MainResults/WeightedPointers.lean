/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnionFind17.MainResults.PathCompression

@[expose] public section

/-!
# Weighted union by parent pointers

[UnionFind17], Section 4.2, attaches the smaller root and adds its
cluster size to the receiving root. Nonroots retain their historical
size. The size at least doubles on every parent edge, so Find can
use logarithmic ranks without updating any other cluster labels.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.UnionFind17.MainResults

/-- Parent pointers with recorded cluster sizes. Once a vertex stops
being a root, its last root size is retained as a rank certificate. -/
structure WeightedForest (V : Type*) (n : ℕ) where
  /-- Parents are fixed exactly at roots. -/
  parent : V → V
  /-- The current root size, or the historical size of a nonroot. -/
  size : V → ℕ
  /-- Every stored size is positive. -/
  pos : ∀ v, 0 < size v
  /-- No stored component size exceeds the vertex budget. -/
  cap : ∀ v, size v ≤ n
  /-- Each proper parent has at least twice the stored size. -/
  doubles : ∀ v, parent v ≠ v → 2 * size v ≤ size (parent v)

namespace WeightedForest

variable {V : Type*} {n : ℕ}

/-- The corresponding rank certificate uses the base-two logarithm
of each recorded size. -/
def toRanked (F : WeightedForest V n) : RankedForest V where
  parent := F.parent
  rank v := Nat.log 2 (F.size v)
  cap := Nat.log 2 n
  rank_le v := Nat.log_mono_right (F.cap v)
  rises v h := by
    have hpow := Nat.pow_log_le_self 2 (F.pos v).ne'
    have hd := F.doubles v h
    have hnext : 2 ^ (Nat.log 2 (F.size v) + 1) ≤ F.size (F.parent v) := by
      rw [Nat.pow_succ]
      omega
    exact (Nat.le_log_iff_pow_le (by decide) (F.pos (F.parent v)).ne').mpr hnext

variable [DecidableEq V]

/-- Attach the smaller of two different roots. The two size records
account for distinct components whose combined size fits in the graph.
Only the smaller root's pointer and the receiving root's size change. -/
def attach (F : WeightedForest V n) (a b : V) (hneq : a ≠ b)
    (_ha : F.parent a = a) (hb : F.parent b = b)
    (hsmall : F.size a ≤ F.size b) (hcap : F.size a + F.size b ≤ n) :
    WeightedForest V n where
  parent v := if v = a then b else F.parent v
  size v := if v = b then F.size a + F.size b else F.size v
  pos v := by
    by_cases h : v = b
    · simp only [ite_eq_left h]
      exact Nat.add_pos_left (F.pos a) _
    · simpa only [ite_eq_right h] using F.pos v
  cap v := by
    by_cases h : v = b
    · simpa only [ite_eq_left h] using hcap
    · simpa only [ite_eq_right h] using F.cap v
  doubles v hne := by
    by_cases hv : v = a
    · subst v
      simp [hneq]
      omega
    · by_cases hvb : v = b
      · subst v
        simp [Ne.symm hneq, hb] at hne
      · simp only [ite_eq_right hv, ite_eq_right hvb] at hne ⊢
        have hd := F.doubles v hne
        by_cases hpar : F.parent v = b
        · simp only [ite_eq_left hpar]
          rw [hpar] at hd
          omega
        · simpa only [ite_eq_right hpar] using hd

/-- The changed parent is exactly the attached root and every other
pointer, including the recipient root, is preserved. -/
theorem attach_parent_spec (F : WeightedForest V n) (a b : V) (hneq : a ≠ b)
    (ha : F.parent a = a) (hb : F.parent b = b)
    (hsmall : F.size a ≤ F.size b) (hcap : F.size a + F.size b ≤ n) :
    let next := F.attach a b hneq ha hb hsmall hcap
    next.parent a = b ∧ next.parent b = b ∧
      (∀ v ≠ a, next.parent v = F.parent v) ∧ next.size b = F.size a + F.size b := by
  simp [attach, hb, Ne.symm hneq]
  intro v hv h
  exact (hv h).elim

/-- A read-only Find on the weighted representation uses at most
`log₂ n` proper parent traversals and returns a genuine root. -/
theorem weighted_find_bound (F : WeightedForest V n) (v : V) :
    F.parent (F.toRanked.findTrace v).1 = (F.toRanked.findTrace v).1 ∧
      (F.toRanked.findTrace v).2.length ≤ Nat.log 2 n := by
  obtain ⟨hroot, hlen⟩ := F.toRanked.find_trace_spec v
  exact ⟨hroot, hlen.trans (Nat.sub_le _ _)⟩

end WeightedForest

end Qatlib.Papers.UnionFind17.MainResults
