/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Discrete.Strings.SquareWords.Model
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Longest square substring reductions

[AkmalJin21], Proposition 5.2, uses the same binary input oracle for
unique search and longest square substring. With at most one marked bit,
the whole even-length word is a square exactly when all bits are zero.
In Theorem 5.1, a uniquely occurring second-half copy of the sampled
pattern determines the shift. We check that implication and the
amplitude-amplification cost product. The numerical quantum lower bound,
periodic multiple-copy cases, and coherent implementations used in the
[locked paper](https://arxiv.org/pdf/2110.09696v2) are separate inputs.
-/

open Qatlib.Foundations.SquareWords.Model

namespace Qatlib.Papers.NearString21.SquareReduction

/-- The empty-or-single-mark promise of unstructured unique search. -/
def AtMostOneMark {n : ℕ} (bits : Fin n → Bool) : Prop :=
  ∀ i j, bits i = true → bits j = true → i = j

/-- Proposition 5.2 of [AkmalJin21]: the length answer on the unchanged
binary oracle distinguishes no mark from one mark. -/
theorem longestSquare_iff_no_mark (d : ℕ) (hd : 0 < d) (bits : Fin (2 * d) → Bool)
    (huniq : AtMostOneMark bits) : longestSquare bits = 2 * d ↔ ∀ i, bits i = false := by
  rw [longestSquare_eq_full_iff d hd]
  constructor
  · intro hsq i
    have hpair (k : Fin d) : bits ⟨k.val, by have := k.isLt; omega⟩ =
        bits ⟨d + k.val, by have := k.isLt; omega⟩ := by
      have hA : k.val < 2 * d := by have := k.isLt; omega
      have hB : d + k.val < 2 * d := by have := k.isLt; omega
      simpa [readSymbol, hA, hB] using hsq.2.2.2 k
    cases hb : bits i
    · rfl
    · exfalso
      by_cases hi : i.val < d
      · let j : Fin (2 * d) := ⟨d + i.val, by omega⟩
        have he : bits i = bits j := hpair ⟨i.val, hi⟩
        have h := congrArg Fin.val (huniq i j hb (he ▸ hb))
        change i.val = d + i.val at h
        omega
      · let k : Fin d := ⟨i.val - d, by have := i.isLt; omega⟩
        let j : Fin (2 * d) := ⟨k.val, by have := k.isLt; omega⟩
        have he : (⟨d + k.val, by have := k.isLt; omega⟩ : Fin (2 * d)) = i := Fin.ext (by
          dsimp [k]
          omega)
        have hread : bits j = bits i := by simpa only [he] using hpair k
        have h := congrArg Fin.val (huniq j i (hread.symm ▸ hb) hb)
        change i.val - d = i.val at h
        have := i.isLt
        omega
  · intro hzero
    refine ⟨hd, by omega, by omega, fun k => ?_⟩
    have hA : k.val < 2 * d := by have := k.isLt; omega
    have hB : d + k.val < 2 * d := by have := k.isLt; omega
    simp [readSymbol, hA, hB, hzero]

variable {α : Type*} {n : ℕ}

/-- A pattern lying in the first half also occurs at the same offset in the second half. -/
theorem pattern_occurs_in_second_half (word : Fin n → α) {start d offset width : ℕ}
    (hs : SquareAt word start d) (hfit : offset + width ≤ d) :
    EqualSpans word (start + offset) (start + d + offset) width := by
  have hb := hs.2.2.1
  refine ⟨by omega, by omega, fun k => ?_⟩
  have hk : offset + k.val < d := by have := k.isLt; omega
  simpa only [Nat.add_assoc] using hs.2.2.2 ⟨offset + k.val, hk⟩

/-- The unique-copy branch of Theorem 5.1 recovers the shift when the search
window admits the actual second-half copy. -/
theorem unique_copy_recovers_shift (word : Fin n → α) {start d offset width found : ℕ}
    (hs : SquareAt word start d) (hfit : offset + width ≤ d) (window : ℕ → Prop)
    (hwindow : window (start + d + offset))
    (hunique : ∀ j, window j → EqualSpans word (start + offset) j width → j = found) :
    found - (start + offset) = d := by
  have he := hunique _ hwindow (pattern_occurs_in_second_half word hs hfit)
  omega

/-- Multiplying the local search cost by the square-root amplification factor
gives the leading term for each length band in Theorem 5.1. -/
theorem amplified_band_term (n d : ℝ) (hd : 0 < d) :
    Real.sqrt d * Real.sqrt (n / d) = Real.sqrt n := by
  rw [← Real.sqrt_mul hd.le]
  congr 1
  field_simp

end Qatlib.Papers.NearString21.SquareReduction
