/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Defect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparison from either endpoint of an increasing action profile
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}

variable {f : ℕ → ℝ}

/-- A test descending from the left endpoint gives a positive lower
estimate after subtracting its value at the right endpoint. -/
theorem Mode.from_left (h : Mode q n s x) (hj : j ≤ n)
    (ht : ∀ m, i < m → m < j → LowerTest q n s x f m)
    (hf : ∀ m, i ≤ m → m ≤ j → f m ≤ f j)
    (hk : i ≤ k) (hk' : k ≤ j) :
    x i*(exp (f i-f k)-exp (f i-f j)) ≤ x k := by
  let c := wave f (-1) i j
  let g := fun m => x i*(wave f (-1) i m-c)
  have hi := h.pos (hk.trans (hk'.trans hj))
  have hc : 0 < c := exp_pos _
  have hl : g i ≤ x i := by
    unfold g
    rw [show wave f (-1) i i = 1 by simp [wave]]
    exact mul_le_of_le_one_right hi.le (sub_le_self _ hc.le)
  have hr : g j ≤ x j := by
    simpa only [g,c,sub_self,mul_zero] using (h.pos hj).le
  have hd (m) (h₁ : i < m) (h₂ : m < j) : defect q n s x g m < defect q n s x x m := by
    rw [h.zero (h₂.le.trans hj)]
    refine (ht m h₁ h₂).subtract i (Or.inr rfl) hi hc ?_
    simp only [c,wave,neg_one_mul,neg_sub,exp_le_exp]
    exact sub_le_sub_left (hf m h₁.le h₂.le) _
  simpa only [g,c,wave,neg_one_mul,neg_sub] using h.compare hj hl hr hd hk hk'

/-- Mirror comparison descending from the right endpoint of the chain segment. -/
theorem Mode.from_right (h : Mode q n s x) (hj : j ≤ n)
    (ht : ∀ m, i < m → m < j → LowerTest q n s x f m)
    (hf : ∀ m, i ≤ m → m ≤ j → f i ≤ f m)
    (hk : i ≤ k) (hk' : k ≤ j) :
    x j*(exp (f k-f j)-exp (f i-f j)) ≤ x k := by
  let c := wave f 1 j i
  let g := fun m => x j*(wave f 1 j m-c)
  have hc : 0 < c := exp_pos _
  have hl : g i ≤ x i := by
    simpa only [g,c,sub_self,mul_zero] using (h.pos (hk.trans (hk'.trans hj))).le
  have hr : g j ≤ x j := by
    unfold g
    rw [show wave f 1 j j = 1 by simp [wave]]
    exact mul_le_of_le_one_right (h.pos hj).le (sub_le_self _ hc.le)
  have hd (m) (h₁ : i < m) (h₂ : m < j) : defect q n s x g m < defect q n s x x m := by
    rw [h.zero (h₂.le.trans hj)]
    refine (ht m h₁ h₂).subtract j (Or.inl rfl) (h.pos hj) hc ?_
    simp only [c,wave,one_mul,exp_le_exp]
    exact sub_le_sub_right (hf m h₁.le h₂.le) _
  simpa only [g,c,wave,one_mul] using h.compare hj hl hr hd hk hk'

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
