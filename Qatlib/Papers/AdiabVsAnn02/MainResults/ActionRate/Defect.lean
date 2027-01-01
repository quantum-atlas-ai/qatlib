/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Signs of the residuals for truncated and untruncated exponential tests
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}

variable {f : ℕ → ℝ} {d A c : ℝ}

/-- The subsolution may be lowered by any positive constant not exceeding
its value at the current site. -/
theorem LowerTest.subtract (h : LowerTest q n s x f i) (a : ℕ) (hd : d = 1 ∨ d = -1)
    (hA : 0 < A) (hc : 0 < c) (hc' : c ≤ wave f d a i) :
    defect q n s x (fun j => A*(wave f d a j-c)) i < 0 := by
  obtain ⟨h₁,h₂⟩ := h d hd
  have he : defect q n s x (fun j => A*(wave f d a j-c)) i =
      A*((excess q n i s x-transfer n s i f d)*(wave f d a i-c)+
        (prevBond n i s+nextBond n i s-transfer n s i f d)*c) := by
    have hh := transfer_eq n s i a f d
    unfold neighborsAt at hh
    unfold defect neighborsAt
    linarith only [congrArg (fun z => A*z) hh]
  rw [he]
  exact mul_neg_of_pos_of_neg hA (add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁.le) (sub_nonneg.mpr hc'))
    (mul_neg_of_neg_of_pos (sub_neg.mpr h₂) hc))

/-- Each normalized supersolution has positive defect. -/
theorem UpperTest.positive (h : UpperTest q n s x f i) (a : ℕ) (hd : d = 1 ∨ d = -1) :
    0 < defect q n s x (wave f d a) i := by
  rw [defect,transfer_eq]
  exact sub_pos.mpr (mul_lt_mul_of_pos_right (h d hd) (exp_pos _))

/-- Sum the two supersolutions starting at the opposite ends of the interval. -/
theorem Mode.upper (h : Mode q n s x) (hj : j ≤ n)
    (ht : ∀ m, i < m → m < j → UpperTest q n s x f m)
    (hk : i ≤ k) (hk' : k ≤ j) :
    x k ≤ exp (f i-f k)+exp (f k-f j) := by
  let g := fun m => wave f (-1) i m+wave f 1 j m
  have hl : x i ≤ g i := by
    have hh : 0 ≤ wave f 1 j i := (exp_pos _).le
    unfold g
    rw [show wave f (-1) i i = 1 by simp [wave]]
    exact (h.unit (hk.trans (hk'.trans hj))).trans (le_add_of_nonneg_right hh)
  have hr : x j ≤ g j := by
    have hh : 0 ≤ wave f (-1) i j := (exp_pos _).le
    unfold g
    rw [show wave f 1 j j = 1 by simp [wave]]
    exact (h.unit hj).trans (le_add_of_nonneg_left hh)
  have hd (m) (h₁ : i < m) (h₂ : m < j) : defect q n s x x m < defect q n s x g m := by
    rw [h.zero (h₂.le.trans hj),show defect q n s x g m =
      defect q n s x (wave f (-1) i) m+defect q n s x (wave f 1 j) m by
        unfold defect neighborsAt g
        ring]
    exact add_pos ((ht _ h₁ h₂).positive i (Or.inr rfl)) ((ht _ h₁ h₂).positive j (Or.inl rfl))
  simpa only [g,wave,neg_one_mul,neg_sub,one_mul] using h.compare hj hl hr hd hk hk'

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
