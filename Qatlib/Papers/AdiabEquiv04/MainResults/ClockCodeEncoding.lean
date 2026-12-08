/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockTermCode

@[expose] public section

/-!
# Bit encoding for local clock term addresses

For the finite descriptions in [AharonovEtAl2007Adiabatic], Theorem 3.1,
the term kind and wire addresses have a self-delimiting bit encoding.
An encoded propagation address refers to a gate in the supplied circuit's
gate table. The bit count here concerns the endpoint address lists and
is independent of the numerical representation chosen for that input table.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdiabEquiv04.MainResults

namespace ClockTermCode

/-- A term has a tag followed by zero, one, or three natural-number fields. -/
def words {n L : ℕ} : ClockTermCode n L → List ℕ
  | .clockInit => [0]
  | .input wire => [1, wire.val]
  | .clockPenalty edge => [2, edge.val]
  | .propagation step first second => [3, step.val, first.val, second.val]

/-- A unary word, terminated by a false bit, represents one address field. -/
def unaryWord (n : ℕ) : List Bool := List.replicate n true ++ [false]

/-- Read the next unary word and retain the unread suffix. -/
def readUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: tail => some (0, tail)
  | true :: tail => (readUnary tail).map (fun w => (w.1 + 1, w.2))

/-- A unary word can be recovered in front of any unread suffix. -/
private theorem read_unary_word (n : ℕ) (tail : List Bool) :
    readUnary (unaryWord n ++ tail) = some (n, tail) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [unaryWord, List.replicate_succ, List.cons_append, readUnary]
    change (readUnary (unaryWord n ++ tail)).map (fun w => (w.1 + 1, w.2)) = _
    rw [ih]
    rfl

/-- The self-delimiting bits for one term address. -/
def bits {n L : ℕ} (a : ClockTermCode n L) : List Bool := a.words.flatMap unaryWord

/-- Parse one addressed term, checking its indices against the given
computation and clock lengths. -/
def readBits (n L : ℕ) (input : List Bool) : Option (ClockTermCode n L × List Bool) := do
  let (kind, rest) ← readUnary input
  match kind with
  | 0 => some (.clockInit, rest)
  | 1 =>
    let (wire, rest) ← readUnary rest
    if h : wire < n then some (.input ⟨wire, h⟩, rest) else none
  | 2 =>
    let (edge, rest) ← readUnary rest
    if h : edge < L - 1 then some (.clockPenalty ⟨edge, h⟩, rest) else none
  | 3 =>
    let (step, rest) ← readUnary rest
    let (first, rest) ← readUnary rest
    let (second, rest) ← readUnary rest
    if hs : step < L then
      if hf : first < n then
        if ht : second < n then
          some (.propagation ⟨step, hs⟩ ⟨first, hf⟩ ⟨second, ht⟩, rest)
        else none
      else none
    else none
  | _ => none

/-- The decoder recovers any encoded term without consuming the following
unread bits. -/
theorem read_bits_roundtrip {n L : ℕ} (a : ClockTermCode n L) (tail : List Bool) :
    readBits n L (a.bits ++ tail) = some (a, tail) := by
  cases a with
  | clockInit =>
    simp [readBits, bits, words, read_unary_word]
  | input wire =>
    simp [readBits, bits, words, List.append_assoc, read_unary_word, wire.isLt]
  | clockPenalty edge =>
    simp [readBits, bits, words, List.append_assoc, read_unary_word, edge.isLt]
  | propagation step first second =>
    simp [readBits, bits, words, List.append_assoc, read_unary_word,
      step.isLt, first.isLt, second.isLt]

/-- Encode the full endpoint description as a concatenation of its
self-delimiting term addresses. -/
def encode {n L : ℕ} (as : List (ClockTermCode n L)) : List Bool :=
  as.flatMap bits

/-- Decode the given number of term addresses and return the unused suffix. -/
def read (n L : ℕ) : ℕ → List Bool → Option (List (ClockTermCode n L) × List Bool)
  | 0, stream => some ([], stream)
  | count + 1, stream => do
    let (a, rest) ← readBits n L stream
    let (as, rest) ← read n L count rest
    pure (a :: as, rest)

/-- The encoded endpoint list round-trips at its known number of terms. -/
theorem read_encode_roundtrip {n L : ℕ} (as : List (ClockTermCode n L)) (tail : List Bool) :
    read n L as.length (encode as ++ tail) = some (as, tail) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    change read n L (as.length + 1) ((a.bits ++ encode as) ++ tail) = _
    rw [List.append_assoc, read, read_bits_roundtrip]
    simp [ih]

/-- Every numerical field fits in at most `n + L + 4` bits with its unary delimiter. -/
private theorem word_bits_le {n L : ℕ} (a : ClockTermCode n L) (w : ℕ) (hw : w ∈ a.words) :
    (unaryWord w).length ≤ n + L + 4 := by
  simp only [unaryWord, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  cases a <;> simp [words] at hw <;> omega

/-- A concatenation of bounded-length words has the corresponding product bound. -/
private theorem flat_map_length_le {α β : Type} (f : α → List β) (xs : List α) (bound : ℕ)
    (h : ∀ x ∈ xs, (f x).length ≤ bound) : (xs.flatMap f).length ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    exact (Nat.add_le_add (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))).trans_eq (Nat.add_comm _ _)

/-- A single term address uses no more than four bounded-length fields. -/
theorem bits_length_le {n L : ℕ} (a : ClockTermCode n L) :
    a.bits.length ≤ 4 * (n + L + 4) := by
  have hw : a.words.length ≤ 4 := by cases a <;> simp [words]
  exact (flat_map_length_le unaryWord a.words (n + L + 4) (word_bits_le a)).trans
    (Nat.mul_le_mul_right _ hw)

/-- The bit length of any term address list is at most its number of terms
times the four-field bound. -/
theorem encode_length_le {n L : ℕ} (as : List (ClockTermCode n L)) :
    (encode as).length ≤ as.length * (4 * (n + L + 4)) :=
  flat_map_length_le bits as _ (fun a _ => bits_length_le a)

/-- The initial address description has polynomial bit length in the
number of computational and clock wires. -/
theorem initial_bits_length_le {n L : ℕ} (hL : 2 ≤ L) :
    (encode (initial n L)).length ≤ (n + L) * (4 * (n + L + 4)) := by
  simpa only [initial_length hL] using encode_length_le (initial n L)

/-- The final address description has polynomial bit length in the
number of computational and clock wires. -/
theorem final_bits_length_le {n L : ℕ} (wires : Fin L → Fin n × Fin n) :
    (encode (final wires)).length ≤ (L + n + (L - 1)) * (4 * (n + L + 4)) := by
  simpa only [final_length wires] using encode_length_le (final wires)

end ClockTermCode

end Qatlib.Papers.AdiabEquiv04.MainResults
