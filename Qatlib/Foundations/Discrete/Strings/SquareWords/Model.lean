/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# Square substrings and symbol access

A square has two consecutive, equal nonempty halves. [AkmalJin21], Section
2.3, accesses the input by symbol address. On binary symbols, the basis
query XORs the input bit into a target bit and preserves its address.
-/

namespace Qatlib.Foundations.SquareWords.Model

variable {α : Type*} {n : ℕ}

/-- XORing the same bit two times restores the target. -/
theorem xor_cancel (b x : Bool) : ((b ^^ x) ^^ x) = b := by
  cases b <;> cases x <;> rfl

/-- The exact binary specialization of the source's addressed XOR query. -/
def binaryQuery (bits : Fin n → Bool) : (Fin n × Bool) ≃ (Fin n × Bool) where
  toFun q := (q.1, q.2 ^^ bits q.1)
  invFun q := (q.1, q.2 ^^ bits q.1)
  left_inv q := Prod.ext rfl (xor_cancel q.2 (bits q.1))
  right_inv q := Prod.ext rfl (xor_cancel q.2 (bits q.1))

/-- A total read with an absent value beyond the input. -/
def readSymbol (word : Fin n → α) (i : ℕ) : Option α :=
  if h : i < n then some (word ⟨i, h⟩) else none

/-- Two fitting spans with the same symbols at every relative position. -/
def EqualSpans (word : Fin n → α) (i j d : ℕ) : Prop :=
  i + d ≤ n ∧ j + d ≤ n ∧ ∀ k : Fin d, readSymbol word (i + k.val) = readSymbol word (j + k.val)

/-- The substring at `start` with two halves of length `d` is a square. -/
def SquareAt (word : Fin n → α) (start d : ℕ) : Prop :=
  0 < d ∧ EqualSpans word start (start + d) d

instance instSquareAtDecidable [DecidableEq α] (word : Fin n → α) (i d : ℕ) :
    Decidable (SquareAt word i d) := by
  unfold SquareAt EqualSpans
  infer_instance

/-- A square with this half length exists at a valid start. -/
def HasSquare (word : Fin n → α) (d : ℕ) : Prop := ∃ i : Fin (n + 1), SquareAt word i.val d

instance instHasSquareDecidable [DecidableEq α] (word : Fin n → α) (d : ℕ) :
    Decidable (HasSquare word d) := by
  unfold HasSquare
  infer_instance

/-- The longest square length, with `0` denoting absence. This finite maximum is a specification. -/
def longestSquare [DecidableEq α] (word : Fin n → α) : ℕ :=
  2 * Nat.findGreatest (HasSquare word) (n / 2)

/-- For positive half length `d`, an input of length `2d` attains the total length precisely
when it is itself a square. -/
theorem longestSquare_eq_full_iff [DecidableEq α] (d : ℕ) (hd : 0 < d) (word : Fin (2 * d) → α) :
    longestSquare word = 2 * d ↔ SquareAt word 0 d := by
  unfold longestSquare
  have hdiv : 2 * d / 2 = d := by omega
  rw [hdiv]
  constructor
  · intro h
    have hfind : Nat.findGreatest (HasSquare word) d = d := by omega
    obtain ⟨i, hi⟩ := Nat.findGreatest_of_ne_zero hfind (ne_of_gt hd)
    have hz : i.val = 0 := by have := hi.2.2.1; omega
    simpa only [hz] using hi
  · intro h
    have hs : HasSquare word d := ⟨0, h⟩
    rw [Nat.findGreatest_eq hs]

end Qatlib.Foundations.SquareWords.Model
