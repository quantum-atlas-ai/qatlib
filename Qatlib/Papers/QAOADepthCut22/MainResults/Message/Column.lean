/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Stability

@[expose] public section

/-!
# Column updates on a restricted set of histories

For a positive row index the two boundary terms in the paired
expectation cancel at every positive level below the row. This gives
the test on line 8 of the iteration on page 36.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


variable (β γ : Fin p → ℝ) (m : ℕ) (r s : Fin p)

/-- Factor used when accumulating a positive column. -/
def rowFactor (a : Bits p) :=
  if T a = 0 ∨ r.val < T a then zz (a (left r)) (a (left s)) else 0

private def discarded (a : Bits p) :=
  zz (a (left r)) (a (left s)) - rowFactor r s a

private theorem discarded_prime (hrs : r < s) (a : Bits p) :
    discarded r s (prime a) = discarded r s a := by
  simp only [discarded,rowFactor,prime_level]
  split
  · simp only [sub_self]
  · rename_i h
    have hr : ¬ r.val < T a := fun hl => h (Or.inr hl)
    have hs : ¬ s.val < T a := not_lt.mpr ((le_of_not_gt hr).trans hrs.le)
    simp only [prime_left,ite_eq_right hr,ite_eq_right hs]

private theorem discarded_sum (hrs : r < s) :
    ∑ a with T a ≤ s.val, weight β γ m a * discarded r s a = 0 := by
  let g (a : Bits p) := if T a ≤ s.val then discarded r s a else 0
  have he : ∑ a with T a ≤ s.val, weight β γ m a * discarded r s a =
      ∑ a, weight β γ m a * g a := by
    simp only [g,Finset.sum_filter,mul_ite,mul_zero]
  rw [he,paired_expectation]
  have hg (a : Bits p) : g (prime a) = g a := by
    simp only [g,prime_level,discarded_prime r s hrs]
  simp only [hg,sub_self,mul_zero,Finset.sum_const_zero,add_zero]
  refine Finset.sum_eq_zero fun a ha => ?_
  have hz := (symmetric_iff a).mpr (Finset.mem_filter.mp ha).2
  simp only [g,discarded,rowFactor,hz,zero_le,true_or,ite_true,sub_self,mul_zero]

/-- Eq. (A.34), with the zero-level histories included in the same sum. -/
theorem G_column (hrs : r < s) :
    G β γ m (left r) (left s) =
      ∑ a with T a ≤ s.val, weight β γ m a * rowFactor r s a := by
  have h := discarded_sum β γ m r s hrs
  simp only [discarded,mul_sub,Finset.sum_sub_distrib] at h
  exact (G_restrict β γ m hrs (Or.inl rfl)).trans (sub_eq_zero.mp h)

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
