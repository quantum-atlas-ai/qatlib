/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Basic

@[expose] public section

/-!
# Find and path compression on a ranked forest

[UnionFind17], Section 4.2, follows parent pointers to the root and
rewrites the traversed parents to that root. Strictly increasing
ranks make the search terminate and give an exact bound for the
pointer reads and writes of a find. This is a per-operation bound.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.UnionFind17.MainResults

/-- A ranked parent forest. Fixed points represent roots. -/
structure RankedForest (V : Type*) where
  /-- The current parent of each vertex. -/
  parent : V → V
  /-- Ranks increase along every nontrivial parent pointer. -/
  rank : V → ℕ
  /-- The shared upper bound on the ranks. -/
  cap : ℕ
  /-- Every vertex satisfies the rank bound. -/
  rank_le : ∀ v, rank v ≤ cap
  /-- A proper parent necessarily has larger rank. -/
  rises : ∀ v, parent v ≠ v → rank v < rank (parent v)

namespace RankedForest

variable {V : Type*} [DecidableEq V]

/-- Follow the parents, returning the endpoint and the actual list
of vertices whose nontrivial pointers were followed. -/
def climb (F : RankedForest V) : ℕ → V → V × List V
  | 0, v => (v, [])
  | n + 1, v =>
    if F.parent v = v then (v, [])
    else
      let result := F.climb n (F.parent v)
      (result.1, v :: result.2)

omit [DecidableEq V] in
private theorem fixed_of_cap (F : RankedForest V) (v : V) (h : F.cap ≤ F.rank v) :
    F.parent v = v := by
  by_contra hn
  exact (not_lt_of_ge ((F.rank_le (F.parent v)).trans h)) (F.rises v hn)

private theorem climb_rank (F : RankedForest V) (n : ℕ) (v : V) :
    F.rank v ≤ F.rank (F.climb n v).1 := by
  induction n generalizing v with
  | zero => simp [climb]
  | succ n ih =>
    by_cases h : F.parent v = v
    · simp [climb, h]
    · simpa only [climb, ite_eq_right h] using (F.rises v h).le.trans (ih (F.parent v))

/-- With enough steps to exhaust the rank budget, Find reaches an
actual fixed point of the parent map. -/
theorem climb_reaches_root (F : RankedForest V) (n : ℕ) (v : V)
    (hbudget : F.cap ≤ F.rank v + n) : F.parent (F.climb n v).1 = (F.climb n v).1 := by
  induction n generalizing v with
  | zero => simpa only [climb, Nat.add_zero] using F.fixed_of_cap v (by omega)
  | succ n ih =>
    by_cases h : F.parent v = v
    · simpa only [climb, ite_eq_left h] using h
    · have hr := F.rises v h
      simpa only [climb, ite_eq_right h] using ih (F.parent v) (by omega)

/-- The recorded path has at most one pointer traversal per available rank. -/
theorem climb_path_budget (F : RankedForest V) (n : ℕ) (v : V) :
    (F.climb n v).2.length ≤ n := by
  induction n generalizing v with
  | zero => simp [climb]
  | succ n ih =>
    by_cases h : F.parent v = v
    · simp [climb, h]
    · simpa only [climb, ite_eq_right h, List.length_cons] using Nat.succ_le_succ (ih (F.parent v))

/-- Every vertex whose pointer was followed has strictly smaller
rank than the endpoint. -/
theorem climb_path_lower_rank (F : RankedForest V) (n : ℕ) (v u : V)
    (hu : u ∈ (F.climb n v).2) : F.rank u < F.rank (F.climb n v).1 := by
  induction n generalizing v with
  | zero => simp [climb] at hu
  | succ n ih =>
    by_cases h : F.parent v = v
    · simp [climb, h] at hu
    · simp only [climb, ite_eq_right h, List.mem_cons] at hu ⊢
      rcases hu with rfl | hu
      · exact (F.rises u h).trans_le (F.climb_rank n (F.parent u))
      · exact ih (F.parent v) hu

/-- The actual Find trace uses the tight rank budget for its start vertex. -/
def findTrace (F : RankedForest V) (v : V) : V × List V := F.climb (F.cap - F.rank v) v

/-- The resulting label is a root and the traversal takes at most
the remaining rank budget in parent edges. -/
theorem find_trace_spec (F : RankedForest V) (v : V) :
    F.parent (F.findTrace v).1 = (F.findTrace v).1 ∧ (F.findTrace v).2.length ≤ F.cap - F.rank v := by
  refine ⟨F.climb_reaches_root _ _ ?_, F.climb_path_budget _ _⟩
  have h := F.rank_le v
  omega

/-- Redirect the exact path followed by Find to its reached root. -/
def compressed (F : RankedForest V) (v : V) : RankedForest V where
  parent u := if u ∈ (F.findTrace v).2 then (F.findTrace v).1 else F.parent u
  rank := F.rank
  cap := F.cap
  rank_le := F.rank_le
  rises u h := by
    by_cases hmem : u ∈ (F.findTrace v).2
    · have hlt : F.rank u < F.rank (F.findTrace v).1 := by
        unfold findTrace
        exact F.climb_path_lower_rank _ _ _ hmem
      simpa only [ite_eq_left hmem] using hlt
    · simp only [ite_eq_right hmem] at h ⊢
      exact F.rises u h

/-- Compression keeps the reached root fixed and installs its label
as the immediate parent of every visited vertex. -/
theorem compressed_path_root (F : RankedForest V) (v : V) :
    (F.compressed v).parent (F.findTrace v).1 = (F.findTrace v).1 ∧
      ∀ u ∈ (F.findTrace v).2, (F.compressed v).parent u = (F.findTrace v).1 := by
  refine ⟨?_, fun u hu => by simp [compressed, hu]⟩
  have hroot := (F.find_trace_spec v).1
  simp [compressed, hroot]

/-- Each traversal can be charged one parent read and one optional
parent write. The root test accounts for one further read. -/
theorem find_compression_budget (F : RankedForest V) (v : V)
    (n : ℕ) (hrank : 2 ^ F.cap ≤ n) :
    2 * (F.findTrace v).2.length + 1 ≤ 2 * Nat.log 2 n + 1 := by
  have hcap := (Nat.le_log_iff_pow_le (by decide : 1 < 2)
    (lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hrank).ne').mpr hrank
  have htrace := (F.find_trace_spec v).2
  omega

end RankedForest

end Qatlib.Papers.UnionFind17.MainResults
