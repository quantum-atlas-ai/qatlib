/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Three-way sign tests for exact phase selection

A comparison program only needs the negative, zero and positive branches.
These elementary rules keep the zero branch through all later projections.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle

/-- Two scalars give identical three-way comparison output. -/
def Same (x y : ℝ) : Prop := (x < 0 ↔ y < 0) ∧ (0 < x ↔ 0 < y)

namespace Same

variable {a b c d : ℝ}

/-- Any real value matches its own sign. -/
@[refl] theorem refl (a : ℝ) : Same a a := ⟨Iff.rfl, Iff.rfl⟩

/-- Matching signs do not depend on the order of the inputs. -/
@[symm] theorem symm (h : Same a b) : Same b a := ⟨h.1.symm, h.2.symm⟩

/-- A shared sign comparison composes transitively. -/
theorem trans (h : Same a b) (h' : Same b c) : Same a c :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- A zero in either evaluation forces a zero in the other. -/
theorem eq_zero (h : Same a b) : a = 0 ↔ b = 0 := by
  constructor
  · intro ha
    exact le_antisymm (le_of_not_gt (fun hl => ha.not_gt (h.2.mpr hl)))
      (le_of_not_gt (fun hl => ha.not_lt (h.1.mpr hl)))
  · intro hb
    exact le_antisymm (le_of_not_gt (fun hl => hb.not_gt (h.2.mp hl)))
      (le_of_not_gt (fun hl => hb.not_lt (h.1.mp hl)))

/-- Two strictly positive values have the same sign. -/
theorem pos (ha : 0 < a) (hb : 0 < b) : Same a b :=
  ⟨iff_of_false ha.not_gt hb.not_gt, iff_of_true ha hb⟩

/-- Two strictly negative values have the same sign. -/
theorem neg (ha : a < 0) (hb : b < 0) : Same a b :=
  ⟨iff_of_true ha hb, iff_of_false ha.not_gt hb.not_gt⟩

/-- Two zero evaluations match. -/
theorem zero (ha : a = 0) (hb : b = 0) : Same a b := by
  rw [ha, hb]

/-- Signs of products follow from signs of the two factors. -/
theorem mul (h : Same a b) (g : Same c d) : Same (a * c) (b * d) := by
  unfold Same
  simp only [mul_neg_iff, mul_pos_iff, h.1, h.2, g.1, g.2, and_self]

/-- Cancel factors with a common nonzero sign. -/
theorem of_mul (h : Same (a * c) (b * d)) (g : Same a b) (ha : a ≠ 0) : Same c d := by
  rcases ha.lt_or_gt with hl|hr
  · have hb := g.1.mp hl
    simpa only [Same, mul_neg_iff, mul_pos_iff, hl, hb, hl.not_gt, hb.not_gt,
      true_and, false_and, or_false, false_or, and_comm] using h
  · have hb := g.2.mp hr
    simpa only [Same, mul_neg_iff, mul_pos_iff, hr, hb, hr.not_gt, hb.not_gt,
      true_and, false_and, or_false, false_or] using h

/-- Equal signs remain equal after raising to any natural power. -/
theorem power (h : Same a b) (j : ℕ) : Same (a ^ j) (b ^ j) := by
  induction j with
  | zero => simp [Same]
  | succ j ih => rw [pow_succ, pow_succ]; exact ih.mul h

/-- Equality of signs of two values is preserved by reversing the axis. -/
theorem opposite (h : Same a b) : Same (-a) (-b) := by
  simpa [Same] using And.intro h.2 h.1

end Same

end Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle
