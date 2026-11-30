/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Set.Prod

@[expose] public section

/-!
# Deterministic classical prefixes

A two-party bit protocol is a tree whose internal nodes apply a test to the sending party's
local input. Each complete transcript has a rectangular fiber. The depth is a uniform bit
budget, even when some branches are shorter. The tree uses neither random coins nor quantum
operations.
-/

namespace Qatlib.Concepts.HybridComm

/-- A deterministic bit tree. The next sender and local test are public functions of the path. -/
inductive ClassicalPrefix (X Y : Type*) where
  | stop
  | alice (bit : X → Bool) (next : Bool → ClassicalPrefix X Y)
  | bob (bit : Y → Bool) (next : Bool → ClassicalPrefix X Y)

namespace ClassicalPrefix

variable {X Y : Type*}

/-- The bits sent, in order, up to the stopping node. -/
def transcript : ClassicalPrefix X Y → X → Y → List Bool
  | .stop, _, _ => []
  | .alice bit next, x, y => bit x :: (next (bit x)).transcript x y
  | .bob bit next, x, y => bit y :: (next (bit y)).transcript x y

/-- The maximum path length in the tree, including paths that no input realizes. -/
def bitBudget : ClassicalPrefix X Y → ℕ
  | .stop => 0
  | .alice _ next => max (next false).bitBudget (next true).bitBudget + 1
  | .bob _ next => max (next false).bitBudget (next true).bitBudget + 1

/-- Every execution sends at most the depth of the tree in bits. -/
theorem transcript_length_le (C : ClassicalPrefix X Y) (x : X) (y : Y) :
    (C.transcript x y).length ≤ C.bitBudget := by
  induction C with
  | stop => simp [transcript, bitBudget]
  | alice bit next ih =>
    cases h : bit x <;>
      simp only [transcript, h, List.length_cons, bitBudget, Nat.add_le_add_iff_right]
    · exact (ih false).trans (Nat.le_max_left ..)
    · exact (ih true).trans (Nat.le_max_right ..)
  | bob bit next ih =>
    cases h : bit y <;>
      simp only [transcript, h, List.length_cons, bitBudget, Nat.add_le_add_iff_right]
    · exact (ih false).trans (Nat.le_max_left ..)
    · exact (ih true).trans (Nat.le_max_right ..)

/-- Complete paths of the tree, including paths that no input realizes. -/
def leafTranscripts : ClassicalPrefix X Y → List (List Bool)
  | .stop => [[]]
  | .alice _ next | .bob _ next =>
    (next false).leafTranscripts.map (false :: ·) ++
      (next true).leafTranscripts.map (true :: ·)

/-- Every actual transcript occurs in the list of complete paths. -/
theorem transcript_mem_leaf_transcripts (C : ClassicalPrefix X Y) (x : X) (y : Y) :
    C.transcript x y ∈ C.leafTranscripts := by
  induction C with
  | stop => simp [transcript, leafTranscripts]
  | alice bit next ih =>
    cases h : bit x <;> simp only [transcript, h, leafTranscripts]
    · exact List.mem_append_left _ (List.mem_map_of_mem (ih false))
    · exact List.mem_append_right _ (List.mem_map_of_mem (ih true))
  | bob bit next ih =>
    cases h : bit y <;> simp only [transcript, h, leafTranscripts]
    · exact List.mem_append_left _ (List.mem_map_of_mem (ih false))
    · exact List.mem_append_right _ (List.mem_map_of_mem (ih true))

/-- At most two to the bit budget many complete paths can occur in the classical tree. -/
theorem leaf_transcripts_length_le (C : ClassicalPrefix X Y) :
    C.leafTranscripts.length ≤ 2 ^ C.bitBudget := by
  induction C with
  | stop => simp [leafTranscripts, bitBudget]
  | alice _ next ih | bob _ next ih =>
    simp only [leafTranscripts, List.length_append, List.length_map, bitBudget, Nat.pow_succ,
      Nat.mul_two]
    exact Nat.add_le_add
      ((ih false).trans (Nat.pow_le_pow_right (by decide) (Nat.le_max_left ..)))
      ((ih true).trans (Nat.pow_le_pow_right (by decide) (Nat.le_max_right ..)))

/-- The two local constraints read off from a putative transcript. A path which does
not end at a stopping node is assigned the empty rectangle. -/
def rectangle : ClassicalPrefix X Y → List Bool → Set X × Set Y
  | .stop, [] => (Set.univ, Set.univ)
  | .stop, _ :: _ => (∅, ∅)
  | .alice .., [] | .bob .., [] => (∅, ∅)
  | .alice bit next, b :: rest =>
    let R := (next b).rectangle rest
    ({x | bit x = b} ∩ R.1, R.2)
  | .bob bit next, b :: rest =>
    let R := (next b).rectangle rest
    (R.1, {y | bit y = b} ∩ R.2)

/-- A pair realizes the transcript precisely when both local constraints hold. -/
theorem transcript_eq_iff (C : ClassicalPrefix X Y) (m : List Bool) (x : X) (y : Y) :
    C.transcript x y = m ↔ x ∈ (C.rectangle m).1 ∧ y ∈ (C.rectangle m).2 := by
  induction C generalizing m with
  | stop => cases m <;> simp [rectangle, transcript]
  | alice bit next ih =>
    cases m with
    | nil => simp [rectangle, transcript]
    | cons b rest =>
      simp only [rectangle, transcript, List.cons.injEq, Set.mem_inter_iff, Set.mem_ofPred_eq]
      by_cases h : bit x = b
      · simp [h, ih b rest]
      · simp [h]
  | bob bit next ih =>
    cases m with
    | nil => simp [rectangle, transcript]
    | cons b rest =>
      simp only [rectangle, transcript, List.cons.injEq, Set.mem_inter_iff, Set.mem_ofPred_eq]
      by_cases h : bit y = b
      · simp [h, ih b rest]
      · simp [h]

/-- The transcript rectangles form a partition in the sense that each pair belongs to
exactly one labeled rectangle. Unreachable transcripts label empty rectangles. -/
theorem exists_unique_rectangle (C : ClassicalPrefix X Y) (x : X) (y : Y) :
    ∃! m, x ∈ (C.rectangle m).1 ∧ y ∈ (C.rectangle m).2 := by
  refine ⟨C.transcript x y, (C.transcript_eq_iff _ x y).mp rfl, ?_⟩
  intro m hm
  exact ((C.transcript_eq_iff m x y).mpr hm).symm

end ClassicalPrefix
end Qatlib.Concepts.HybridComm
