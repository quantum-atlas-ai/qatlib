/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Discrete.Strings.StringAlign.Alignment
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Find

/-!
# Bounded edit distance and Lempel–Ziv factorization

[GibneyEtAl2023BoundedEdit], Definition 4.1 and Section 2. The anchor
decomposition is checked for certified optimal costs, and the LZ77 model
allows an earlier occurrence to overlap the phrase being parsed. The two
resource profiles distinguish input queries from work and output. The
quantum constructions and their asymptotic bounds are external.
-/

@[expose] public section

namespace Qatlib.Papers.BoundedEdit23.EditAnchor

open Qatlib.Concepts.StringAlign.Alignment

/-- A split is an edit anchor when a global optimal cost is realized by
aligning the two pairs of fragments independently. -/
def IsEditAnchor {α : Type} [DecidableEq α] (xs ys us vs : List α) : Prop :=
  ∃ a b, Align xs ys a ∧ Align us vs b ∧ Optimal (xs ++ us) (ys ++ vs) (a + b)

/-- Above the requested threshold an anchor algorithm may return any split. -/
def IsBoundedEditAnchor {α : Type} [DecidableEq α] (xs ys us vs : List α)
    (threshold : Nat) : Prop :=
  IsEditAnchor xs ys us vs ∨
    ∃ cost, Optimal (xs ++ us) (ys ++ vs) cost ∧ threshold < cost

/-- At or below the threshold the bounded anchor must be an edit anchor. -/
theorem edit_anchor_of_within_threshold {α : Type} [DecidableEq α]
    {xs ys us vs : List α} {cost threshold : Nat}
    (result : IsBoundedEditAnchor xs ys us vs threshold)
    (alignment : Align (xs ++ us) (ys ++ vs) cost) (within : cost ≤ threshold) :
    IsEditAnchor xs ys us vs := by
  rcases result with anchor | ⟨optimum, optimal, over⟩
  · exact anchor
  · have lower := optimal.2 cost alignment
    omega

/-- Replacing either half of an optimal anchor cannot lower its edit cost. -/
theorem optimal_fragments_of_edit_anchor {α : Type} [DecidableEq α]
    {xs ys us vs : List α} {a b : Nat}
    (left : Align xs ys a) (right : Align us vs b)
    (global : Optimal (xs ++ us) (ys ++ vs) (a + b)) :
    Optimal xs ys a ∧ Optimal us vs b := by
  constructor
  · refine ⟨left, fun candidate competing => ?_⟩
    have lower := global.2 _ (align_append competing right)
    omega
  · refine ⟨right, fun candidate competing => ?_⟩
    have lower := global.2 _ (align_append left competing)
    omega

/-- An admissible back-reference has an earlier start and equal fragments
of the specified length within the text. -/
def PreviousFactor {α : Type} (text : List α) (start len : Nat) : Prop :=
  0 < len ∧ start + len ≤ text.length ∧
    ∃ earlier < start, fragment text earlier len = fragment text start len

/-- A positive-length previous factor certifies an earlier occurrence of
the first symbol. -/
theorem previous_factor_has_previous_symbol {α : Type} {text : List α}
    {start len : Nat} (factor : PreviousFactor text start len) :
    PreviousFactor text start 1 := by
  rcases factor with ⟨positive, bound, earlier, before, same⟩
  have equalPrefix := congrArg (List.take 1) same
  simp only [fragment, List.take_take, Nat.min_eq_left (by omega : 1 ≤ len)]
    at equalPrefix
  exact ⟨by decide, by omega, earlier, before, equalPrefix⟩

/-- Each LZ77 output record is a literal or a source address and length. -/
inductive Phrase (α : Type) where
  | literal : α → Phrase α
  | copy : Nat → Nat → Phrase α

/-- Number of text characters covered by one output record. -/
def Phrase.length {α : Type} : Phrase α → Nat
  | .literal _ => 1
  | .copy _ len => len

/-- A literal is emitted at a first occurrence. A copy has maximal length
among previous factors at the given offset. -/
def GreedyPhrase {α : Type} (text : List α) (start : Nat) : Phrase α → Prop
  | .literal a => fragment text start 1 = [a] ∧ ¬ PreviousFactor text start 1
  | .copy earlier len =>
      earlier < start ∧ 0 < len ∧ start + len ≤ text.length ∧
      fragment text earlier len = fragment text start len ∧
      ∀ candidate, PreviousFactor text start candidate → candidate ≤ len

/-- A complete sequence of greedy records covers the suffix beginning at
the given offset. -/
inductive GreedyParse {α : Type} (text : List α) : Nat → List (Phrase α) → Prop where
  | done : GreedyParse text text.length []
  | step {start : Nat} {record : Phrase α} {rest : List (Phrase α)} :
      GreedyPhrase text start record →
      GreedyParse text (start + record.length) rest →
      GreedyParse text start (record :: rest)

/-- At a given offset the next phrase length is independent of the choice
of earlier occurrence. -/
theorem greedy_phrase_length_unique {α : Type} {text : List α} {start : Nat}
    {p q : Phrase α} (hp : GreedyPhrase text start p) (hq : GreedyPhrase text start q) :
    p.length = q.length := by
  cases p with
  | literal a =>
    cases q with
    | literal _ => rfl
    | copy j len =>
      rcases hq with ⟨hj, positive, bound, same, _⟩
      exact (hp.2 (previous_factor_has_previous_symbol
        (len := len) ⟨positive, bound, j, hj, same⟩)).elim
  | copy i len =>
    cases q with
    | literal _ =>
      rcases hp with ⟨hi, positive, bound, same, _⟩
      exact (hq.2 (previous_factor_has_previous_symbol
        (len := len) ⟨positive, bound, i, hi, same⟩)).elim
    | copy j other =>
      rcases hp with ⟨hi, lenPositive, lenBound, lenSame, lenMaximal⟩
      rcases hq with ⟨hj, otherPositive, otherBound, otherSame, otherMaximal⟩
      exact Nat.le_antisymm
        (otherMaximal len ⟨lenPositive, lenBound, i, hi, lenSame⟩)
        (lenMaximal other ⟨otherPositive, otherBound, j, hj, otherSame⟩)

/-- Each nonempty suffix admits a next greedy LZ77 record. -/
theorem greedy_phrase_exists {α : Type} (text : List α) (start : Nat)
    (inside : start < text.length) :
    ∃ record, GreedyPhrase text start record := by
  classical
  by_cases seen : PreviousFactor text start 1
  · let len := Nat.findGreatest (PreviousFactor text start) (text.length - start)
    have maximal (candidate : Nat) (valid : PreviousFactor text start candidate) :
        candidate ≤ len :=
      Nat.le_findGreatest (by have := valid.2.1; omega) valid
    have valid : PreviousFactor text start len :=
      Nat.findGreatest_spec (by omega : 1 ≤ text.length - start) seen
    rcases valid with ⟨positive, bound, earlier, before, same⟩
    exact ⟨.copy earlier len, before, positive, bound, same, maximal⟩
  · cases remaining : text.drop start with
    | nil =>
      have short := congrArg List.length remaining
      simp only [List.length_drop, List.length_nil] at short
      omega
    | cons first tail =>
      exact ⟨.literal first, by simp [fragment, remaining], seen⟩

/-- Greedy LZ77 records exist from every offset at or before the end of
the text. -/
theorem greedy_parse_exists {α : Type} (text : List α) (start : Nat)
    (bound : start ≤ text.length) : ∃ records, GreedyParse text start records := by
  suffices ∀ remaining offset : Nat, text.length - offset = remaining →
      offset ≤ text.length → ∃ records, GreedyParse text offset records from
    this _ start rfl bound
  intro remaining
  induction remaining using Nat.strong_induction_on with
  | h remaining ih =>
    intro offset counted within
    by_cases done : offset = text.length
    · subst offset
      exact ⟨[], GreedyParse.done⟩
    · obtain ⟨record, greedy⟩ := greedy_phrase_exists text offset (by omega)
      have stepBounds : 0 < record.length ∧ offset + record.length ≤ text.length := by
        cases record with
        | literal _ => exact ⟨Nat.zero_lt_succ 0, by change offset + 1 ≤ _; omega⟩
        | copy _ _ => exact ⟨greedy.2.1, greedy.2.2.1⟩
      obtain ⟨rest, parsed⟩ := ih (text.length - (offset + record.length))
        (by omega) (offset + record.length) rfl stepBounds.2
      exact ⟨record :: rest, GreedyParse.step greedy parsed⟩

/-- A full parse covers precisely the input length, including overlapping
back-references. -/
theorem greedy_parse_covers {α : Type} {text : List α} {start : Nat}
    {records : List (Phrase α)} (parse : GreedyParse text start records) :
    start + (records.map Phrase.length).sum = text.length := by
  induction parse with
  | done => simp
  | step _ _ ih => simpa [Nat.add_assoc] using ih

/-- Distinct resource counters for the oracle queries, quantum gates, and
classical steps, with output records written by classical steps. -/
structure Resources where
  queries : Nat
  gates : Nat
  classicalSteps : Nat
  outputRecords : Nat
  output_le_classical : outputRecords ≤ classicalSteps

/-- Total time in the paper's query, quantum gate and classical RAM model. -/
def Resources.time (work : Resources) : Nat :=
  work.queries + work.gates + work.classicalSteps

/-- Reporting every parse record consumes at least one step per record. -/
theorem parse_output_le_time {α : Type} (work : Resources) (records : List (Phrase α))
    (reported : work.outputRecords = records.length) :
    records.length ≤ work.time := by
  have output := work.output_le_classical
  unfold Resources.time
  omega

/-- The query growth profile in Theorem 1.1, including distance zero. -/
noncomputable def editQueryProfile (n k : Nat) : ℝ :=
  Real.sqrt n + Real.sqrt ((n : ℝ) * k)

/-- The time growth profile in Theorem 1.1 adds the quadratic edit term. -/
noncomputable def editTimeProfile (n k : Nat) : ℝ :=
  editQueryProfile n k + (k : ℝ) ^ 2

/-- The query and time growth profile in Theorem 1.2, parameterized by
the number of factors in the full parse. -/
noncomputable def parseProfile (n z : Nat) : ℝ :=
  Real.sqrt ((n : ℝ) * z)

end Qatlib.Papers.BoundedEdit23.EditAnchor
