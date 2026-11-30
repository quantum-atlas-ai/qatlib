/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Fin.Basic

@[expose] public section

/-!
# Synchronizing sets for finite words

Definition 3.1 of [JinNogler22] in zero-based coordinates. Symbols are
read only at indices covered by a finite word. Periodicity uses a positive
period witness bounded by the stated threshold.
-/

namespace Qatlib.Foundations.SyncWords.Model

variable {α : Type*} {n : ℕ}

/-- The symbol at a position of a finite word, if present. -/
def symbol (word : Fin n → α) (i : ℕ) : Option α :=
  if hi : i < n then some (word ⟨i, hi⟩) else none

/-- Equal length-`width` windows of a single word, including both bounds. -/
def EqualWindows (word : Fin n → α) (i j width : ℕ) : Prop :=
  i + width ≤ n ∧ j + width ≤ n ∧
    ∀ k : Fin width, symbol word (i + k.val) = symbol word (j + k.val)

/-- A bounded window has a positive period no larger than its length. -/
def HasPeriod (word : Fin n → α) (i width p : ℕ) : Prop :=
  i + width ≤ n ∧ 0 < p ∧ p ≤ width ∧
    ∀ k : Fin (width - p), symbol word (i + k.val) = symbol word (i + (k.val + p))

/-- A length-`3τ-1` window has a period at most `τ/3`. -/
def ShortPeriod (word : Fin n → α) (i τ : ℕ) : Prop :=
  ∃ p, p ≤ τ / 3 ∧ HasPeriod word i (3 * τ - 1) p

/-- The landmark interval of length `τ` starting at `i` has no members of `A`. -/
def LandmarkFree (A : Set ℕ) (i τ : ℕ) : Prop :=
  ∀ k : Fin τ, i + k.val ∉ A

/-- Definition 3.1 of [JinNogler22], with both consistency and density. -/
structure IsSynchronizing (word : Fin n → α) (τ : ℕ) (A : Set ℕ) : Prop where
  scale_pos : 0 < τ
  scale_fits : 2 * τ ≤ n
  bounded : ∀ i ∈ A, i + 2 * τ ≤ n
  consistent : ∀ i j, EqualWindows word i j (2 * τ) → (i ∈ A ↔ j ∈ A)
  dense : ∀ i, i + (3 * τ - 1) ≤ n → (LandmarkFree A i τ ↔ ShortPeriod word i τ)

/-- A subwindow at the same offset preserves equality. -/
theorem EqualWindows.subwindow {word : Fin n → α} {i j len offset width : ℕ}
    (h : EqualWindows word i j len) (hfit : offset + width ≤ len) :
    EqualWindows word (i + offset) (j + offset) width := by
  obtain ⟨hi, hj, heq⟩ := h
  refine ⟨by omega, by omega, fun k => ?_⟩
  have hk : offset + k.val < len := by have := k.isLt; omega
  simpa only [Nat.add_assoc] using heq ⟨offset + k.val, hk⟩

end Qatlib.Foundations.SyncWords.Model
