/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Recursion.Readout
public import Qatlib.Papers.OrderedSearch06.MainResults.Basic

@[expose] public section

/-!
# Arbitrary lengths, first occurrence and repeated insertion from one feasible SDP
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Recursion

open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Papers.OrderedInsert99.MainResults
open Qatlib.Concepts.OrderedOracle.TiSdpBridge Qatlib.Concepts.OrderedOracle
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod

variable {b n k : ℕ} [NeZero b]

/-- All n+1 insertion gaps are handled by one base procedure, including
the position after the last item and the sole position for an empty list. -/
theorem search (h : PaperSDP b k) (hb : 1 < b) (o : Fin n → Bool)
    (t : Fin (n+1)) (he : ∀ i, o i = decide (i.val < t.val)) :
    findGap (procedure h) o = (t.val, recursiveQueryCount k b (n+1)) := by
  rw [find_gap_exact _ hb o t he,queries,recursiveQueryCount]

/-- On an exact power of the block size no padding is charged. -/
theorem power (h : PaperSDP b k) (hb : 1 < b) (o : Fin n → Bool)
    (t : Fin (n+1)) (he : ∀ i, o i = decide (i.val < t.val))
    {d : ℕ} (hn : n + 1 = b ^ d) : findGap (procedure h) o = (t.val,k*d) := by
  rw [find_gap_power_exact _ hb hn o t he,queries]

variable {α : Type*} [LinearOrder α]

/-- The strict threshold inserts at the leftmost position among equal keys. -/
theorem insert (h : PaperSDP b k) (hb : 1 < b) (x : α) (xs : List α)
    (hs : xs.Pairwise (· ≤ ·)) :
    insertWithSearch (procedure h) x xs =
      (xs.orderedInsert (· ≤ ·) x, k*Nat.clog b (xs.length+1)) := by
  rw [insert_with_search_eq _ hb x xs hs,queries]

/-- Sorting returns a sorted permutation and charges the sum of all
comparison calls. The displayed upper bound retains integer ceilings. -/
theorem sort (h : PaperSDP b k) (hb : 1 < b) (xs : List α) :
    let out := sortWithSearch (procedure h) xs
    out.1.Pairwise (· ≤ ·) ∧ out.1.Perm xs ∧
      out.2 = ∑ i ∈ Finset.range xs.length, k*Nat.clog b (i+1) ∧
      out.2 ≤ k*xs.length*Nat.clog b xs.length := by
  intro out
  obtain ⟨ha,hp,hc⟩ := sort_with_search_correct _ hb (queries h).le xs
  refine ⟨ha,hp,?_,hc⟩
  unfold out
  rw [sort_with_search_eq _ hb,queries]

end Qatlib.Papers.OrderedSearch06.MainResults.Recursion
