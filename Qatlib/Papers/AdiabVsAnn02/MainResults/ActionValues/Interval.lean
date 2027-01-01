/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Directed bounds used in checking the action values
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real

/-- Inclusion in a closed interval, with the enclosed value listed first. -/
def Encloses (x l u : ℝ) := l ≤ x ∧ x ≤ u

namespace Encloses

variable {x y l u a b c d : ℝ}

/-- Any value belongs to the corresponding degenerate interval. -/
theorem point (x : ℝ) : Encloses x x x := ⟨le_rfl,le_rfl⟩

/-- Bounds may be rounded outward. -/
theorem widen (hx : Encloses x l u) (hl : a ≤ l) (hu : u ≤ b) :
    Encloses x a b := ⟨hl.trans hx.1,hx.2.trans hu⟩

/-- Addition with independently rounded endpoints. -/
theorem plus (hx : Encloses x l u) (hy : Encloses y a b)
    (hl : c ≤ l+a) (hu : u+b ≤ d) : Encloses (x+y) c d :=
  ⟨hl.trans (add_le_add hx.1 hy.1),(add_le_add hx.2 hy.2).trans hu⟩

/-- Subtraction reverses the interval for the second argument. -/
theorem minus (hx : Encloses x l u) (hy : Encloses y a b)
    (hl : c ≤ l-b) (hu : u-a ≤ d) : Encloses (x-y) c d :=
  ⟨hl.trans (sub_le_sub hx.1 hy.2),(sub_le_sub hx.2 hy.1).trans hu⟩

/-- Product of two nonnegative intervals. -/
theorem times (hx : Encloses x l u) (hy : Encloses y a b)
    (h₀ : 0 ≤ l) (h₁ : 0 ≤ a) (hl : c ≤ l*a) (hu : u*b ≤ d) : Encloses (x*y) c d :=
  ⟨hl.trans (mul_le_mul hx.1 hy.1 h₁ (h₀.trans hx.1)),
    (mul_le_mul hx.2 hy.2 (h₁.trans hy.1) (h₀.trans (hx.1.trans hx.2))).trans hu⟩

/-- Product of two nonpositive intervals. -/
theorem negatives (hx : Encloses x l u) (hy : Encloses y a b)
    (h₀ : u ≤ 0) (h₁ : b ≤ 0) (hl : c ≤ u*b) (hu : l*a ≤ d) : Encloses (x*y) c d := by
  have hm : Encloses (-x) (-u) (-l) := ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩
  have hn : Encloses (-y) (-b) (-a) := ⟨neg_le_neg hy.2,neg_le_neg hy.1⟩
  simpa only [neg_mul_neg] using hm.times hn (neg_nonneg.mpr h₀) (neg_nonneg.mpr h₁)
    (by simpa only [neg_mul_neg] using hl) (by simpa only [neg_mul_neg] using hu)

/-- Squaring a nonnegative interval. -/
theorem square (hx : Encloses x l u) (h₀ : 0 ≤ l)
    (hl : c ≤ l^2) (hu : u^2 ≤ d) : Encloses (x^2) c d := by
  rw [sq] at hl hu ⊢
  exact hx.times hx h₀ h₀ hl hu

/-- Squaring a nonpositive interval. -/
theorem negSquare (hx : Encloses x l u) (h₀ : u ≤ 0)
    (hl : c ≤ u^2) (hu : l^2 ≤ d) : Encloses (x^2) c d := by
  rw [sq] at hl hu ⊢
  exact hx.negatives hx h₀ h₀ hl hu

/-- Directed division by a strictly positive interval. -/
theorem quotient (hx : Encloses x l u) (hy : Encloses y a b)
    (h₀ : 0 < a) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hl : c*b ≤ l) (hu : u ≤ d*a) : Encloses (x/y) c d := by
  have hy' := h₀.trans_le hy.1
  exact ⟨(le_div_iff₀ hy').mpr ((mul_le_mul_of_nonneg_left hy.2 hc).trans (hl.trans hx.1)),
    (div_le_iff₀ hy').mpr (hx.2.trans (hu.trans (mul_le_mul_of_nonneg_left hy.1 hd)))⟩

/-- A square-root enclosure is checked by squaring rational endpoints. -/
theorem radical (hx : Encloses x l u) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hl : c^2 ≤ l) (hu : u ≤ d^2) : Encloses (√x) c d :=
  ⟨(le_sqrt hc ((sq_nonneg _).trans (hl.trans hx.1))).mpr (hl.trans hx.1),
    (sqrt_le_iff).mpr ⟨hd,hx.2.trans hu⟩⟩

end Encloses

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
