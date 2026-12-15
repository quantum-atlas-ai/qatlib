/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Finset.Card
public import Qatlib.Concepts.Discrete.Strings.SubstringEq.Universal

/-!
# Approximate pattern occurrences and reporting

The output models in [KociumakaEtAl2024ApproxMatch], Main Theorems 2 and 3.
Hamming occurrences have fixed-length windows. Edit occurrences may choose an
end position, and their block coverage uses the fragment length bound for
Levenshtein distance. Progressions specify compressed sets of starting positions.
-/

@[expose] public section

namespace Qatlib.Papers.ApproxMatch24.Occurrence

/-- A half-open text fragment. -/
def slice {α : Type} (text : List α) (start finish : Nat) : List α :=
  (text.drop start).take (finish - start)

/-- The length of a valid half-open fragment equals the difference of endpoints. -/
theorem slice_length {α : Type} {text : List α} {start finish : Nat}
    (within : finish ≤ text.length) :
    (slice text start finish).length = finish - start := by
  simp only [slice, List.length_take, List.length_drop]
  exact Nat.min_eq_left (by omega)

/-- Count disagreements between corresponding symbols of equal-length strings. -/
def mismatches {α : Type} [DecidableEq α] : List α → List α → Nat
  | x :: xs, y :: ys => mismatches xs ys + if x = y then 0 else 1
  | _, _ => 0

/-- The Hamming occurrence predicate checks a full pattern-length window. -/
def HammingOccurrence {α : Type} [DecidableEq α]
    (pattern text : List α) (threshold start : Nat) : Prop :=
  start + pattern.length ≤ text.length ∧
    mismatches pattern (slice text start (start + pattern.length)) ≤ threshold

/-- The edit distance interface records the two laws used by the block argument:
deleting the whole string costs its length, and the cost bounds length growth. -/
structure EditMetric (α : Type) where
  distance : List α → List α → Nat
  toEmpty : ∀ pattern, distance pattern [] = pattern.length
  lengthGrowth : ∀ pattern fragment, fragment.length ≤ pattern.length + distance pattern fragment

/-- The endpoint of an edit occurrence may be any legal endpoint at or
after the start, including the start itself. -/
def EditOccurrence {α : Type} (metric : EditMetric α)
    (pattern text : List α) (threshold start : Nat) : Prop :=
  ∃ finish, start ≤ finish ∧ finish ≤ text.length ∧
    metric.distance pattern (slice text start finish) ≤ threshold

/-- When the edit budget pays for deleting the pattern, all starts qualify,
including the endpoint of the text. -/
theorem edit_occurrence_iff_at_large_threshold {α : Type} (metric : EditMetric α)
    {pattern text : List α} {threshold start : Nat} (large : pattern.length ≤ threshold) :
    EditOccurrence metric pattern text threshold start ↔ start ≤ text.length := by
  constructor
  · rintro ⟨finish, before, within, _⟩
    exact before.trans within
  · intro within
    refine ⟨start, Nat.le_refl _, within, ?_⟩
    simpa [slice, metric.toEmpty] using large

/-- An edit occurrence whose start is in a block of size `ceil (m/4)`
is contained in the enlarged window used in Section 6.3. -/
theorem edit_finish_le_block_window {α : Type} (metric : EditMetric α)
    {pattern text : List α} {threshold left start finish : Nat}
    (inBlock : left ≤ start) (blockEnd : start < left + (pattern.length + 3) / 4)
    (ordered : start ≤ finish) (within : finish ≤ text.length)
    (distance : metric.distance pattern (slice text start finish) ≤ threshold) :
    left ≤ finish ∧
      finish ≤ min text.length (left + 5 * pattern.length / 4 + threshold) := by
  have growth := metric.lengthGrowth pattern (slice text start finish)
  rw [slice_length within] at growth
  exact ⟨inBlock.trans ordered, Nat.le_min.mpr ⟨within, by omega⟩⟩

/-- A finite arithmetic progression of starting positions. -/
structure Progression where
  first : Nat
  stride : Nat
  count : Nat

/-- List expansion of a single progression, one entry per term. -/
def Progression.expand (progression : Progression) : List Nat :=
  (List.range progression.count).map fun i => progression.first + i * progression.stride

/-- The model of reporting approximation results as a collection of progressions. -/
def reportedPositions (report : List Progression) : Finset Nat :=
  (report.flatMap Progression.expand).toFinset

/-- A reported position belongs to at least one record with an in-range
progression index. This includes empty and overlapping progressions. -/
theorem mem_reported_positions_iff {report : List Progression} {position : Nat} :
    position ∈ reportedPositions report ↔
      ∃ progression ∈ report, ∃ i < progression.count,
        position = progression.first + i * progression.stride := by
  simp only [reportedPositions, List.mem_toFinset, List.mem_flatMap,
    Progression.expand, List.mem_map, List.mem_range, eq_comm]

/-- If a list explicitly writes every reported start, the list length is
at least the number of distinct occurrences, even when records overlap. -/
theorem reported_count_le_explicit_length (report : List Progression)
    (written : List Nat) (covers : ∀ position ∈ reportedPositions report, position ∈ written) :
    (reportedPositions report).card ≤ written.length := by
  have included : reportedPositions report ⊆ written.toFinset := by
    intro position present
    exact List.mem_toFinset.mpr (covers position present)
  exact (Finset.card_le_card included).trans (List.toFinset_card_le written)

end Qatlib.Papers.ApproxMatch24.Occurrence
