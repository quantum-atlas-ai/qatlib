/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-!
# Counting finite histories with a stopping time

A capped history stores its length and its actual entries. Summing over the
possible lengths gives its exact cardinality and a log₂ bound with the
length overhead `log₂ (T + 1)`. This counts a full finite record space and
computes the entropy of its uniform law. The adaptive quantum instrument
and its guarded entropy accumulation require additional constructions.
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Concepts.LocalResampling

/-- A record of length at most `T`, with its entries indexed by its actual length. -/
abbrev CappedHistory (A : Type*) (T : ℕ) := Σ t : Fin (T + 1), Fin t.val → A

/-- The capped record space contains the empty history, even over an empty alphabet. -/
def emptyCappedHistory (A : Type*) (T : ℕ) : CappedHistory A T :=
  ⟨⟨0, Nat.succ_pos T⟩, Fin.elim0⟩

/-- Each length contributes the number of words of that length over the alphabet. -/
theorem card_cappedHistory (A : Type*) [Fintype A] (T : ℕ) :
    Fintype.card (CappedHistory A T) = ∑ t : Fin (T + 1), Fintype.card A ^ t.val := by
  simp only [CappedHistory, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin]

/-- A capped history space always has positive cardinality. -/
theorem card_cappedHistory_pos (A : Type*) [Fintype A] (T : ℕ) :
    0 < Fintype.card (CappedHistory A T) :=
  Fintype.card_pos_iff.mpr ⟨emptyCappedHistory A T⟩

/-- There are `T + 1` lengths, each with at most as many words as the longest length. -/
theorem card_cappedHistory_le (A : Type*) [Fintype A] [Nonempty A] (T : ℕ) :
    Fintype.card (CappedHistory A T) ≤ (T + 1) * Fintype.card A ^ T := by
  rw [card_cappedHistory]
  calc
    (∑ t : Fin (T + 1), Fintype.card A ^ t.val) ≤
        ∑ _ : Fin (T + 1), Fintype.card A ^ T := by
      exact Finset.sum_le_sum (fun t _ => Nat.pow_le_pow_right Fintype.card_pos
        (Nat.lt_succ_iff.mp t.isLt))
    _ = _ := by simp

/-- The base-two logarithm of the number of possible complete records. -/
noncomputable def cappedHistoryBits (A : Type*) [Fintype A] (T : ℕ) : ℝ :=
  Real.log (Fintype.card (CappedHistory A T)) / Real.log 2

/-- The entropy in natural-log units of uniform weights on the actual record space. -/
noncomputable def uniformCappedHistoryEntropy (A : Type*) [Fintype A] (T : ℕ) : ℝ :=
  -∑ _ : CappedHistory A T,
    (Fintype.card (CappedHistory A T) : ℝ)⁻¹ *
      Real.log (Fintype.card (CappedHistory A T) : ℝ)⁻¹

/-- The entropy of the uniform law is the logarithm of the history cardinality. -/
theorem uniformCappedHistoryEntropy_eq_log (A : Type*) [Fintype A] (T : ℕ) :
    uniformCappedHistoryEntropy A T = Real.log (Fintype.card (CappedHistory A T)) := by
  have hcard : (Fintype.card (CappedHistory A T) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_cappedHistory_pos A T).ne'
  simp only [uniformCappedHistoryEntropy, Real.log_inv, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_neg, neg_neg, ← mul_assoc,
    mul_inv_cancel₀ hcard, one_mul]

/-- Storing the variable length adds at most `log₂ (T + 1)` to the word budget. -/
theorem cappedHistoryBits_le (A : Type*) [Fintype A] [Nonempty A] (T : ℕ) :
    cappedHistoryBits A T ≤ Real.log (T + 1) / Real.log 2 +
      (T : ℝ) * (Real.log (Fintype.card A) / Real.log 2) := by
  have hcard : (0 : ℝ) < Fintype.card (CappedHistory A T) := by
    exact_mod_cast card_cappedHistory_pos A T
  have halphabet : (0 : ℝ) < Fintype.card A := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  have hlength : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hbound : (Fintype.card (CappedHistory A T) : ℝ) ≤
      ((T : ℝ) + 1) * (Fintype.card A : ℝ) ^ T := by
    exact_mod_cast card_cappedHistory_le A T
  calc
    cappedHistoryBits A T ≤ Real.log (((T : ℝ) + 1) * (Fintype.card A : ℝ) ^ T) /
        Real.log 2 :=
      div_le_div_of_nonneg_right (Real.log_le_log hcard hbound) (Real.log_pos (by norm_num)).le
    _ = _ := by
      rw [Real.log_mul hlength.ne' (pow_ne_zero _ halphabet.ne'), Real.log_pow,
        add_div, mul_div_assoc]

end Qatlib.Concepts.LocalResampling
