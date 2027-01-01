/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Cross
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A determinant test for strict terminal-mixer bounds

Use the basis consisting of the zero-angle and supplied-angle
responses. A determinant in this basis avoids division by a small
sine. Its factorization remains true if the two responses coincide.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

open Definitions Real

namespace Terminal

/-- Determinant of the tested quadratic form in two known directions. -/
def det (a v b c m : ℝ) := (m-a)*(m-v) - (c*m-b)^2

private theorem factor (o x y n c s m : ℝ) (hc : s^2 + c^2 = 1) (hn : n^2 - x^2 = y^2) :
    det (o+x) (o+(2*c^2-1)*x+2*s*c*y) (c*(o+x)+s*y) c m =
      s^2 * (m-(o+n)) * (m-(o-n)) := by
  unfold det
  linear_combination (x^2-(m-o)^2) * hc + s^2 * hn

variable {p : ℕ} (β : Fin p → ℝ) (γ : Fin (p+1) → ℝ)

/-- The determinant uses only full input data and the zero-terminal row. -/
def test (θ m : ℝ) :=
  det (score β γ 0) (score β γ θ)
    (mixed γ (row (append β 0) γ) (row (append β θ) γ)) (Real.cos (2*θ)) m

private theorem at_zero : score β γ 0 = offset β γ + (vector β γ).re := by
  rw [interpolate]
  simp

/-- The two roots of the test are exactly the extreme values when the
supplied measurement basis is nondegenerate. -/
theorem test_eq (θ m : ℝ) :
    test β γ θ m = Real.sin (2*θ)^2 * (m-peak β γ) *
      (m-(offset β γ - ‖vector β γ‖)) := by
  rw [test,cross,at_zero,interpolate β γ θ,show 4*θ = 2*(2*θ) by ring,
    Real.cos_two_mul,Real.sin_two_mul]
  exact factor _ _ _ _ _ _ _ (Real.sin_sq_add_cos_sq _) (Complex.sq_norm_sub_sq_re _)

/-- A negative determinant certifies a strict lower bound. -/
theorem lower_test {θ m : ℝ} (h : test β γ θ m < 0) : m < peak β γ := by
  by_contra! he
  have hl : offset β γ - ‖vector β γ‖ ≤ m := by
    unfold peak at he
    linarith only [he,norm_nonneg (vector β γ)]
  rw [test_eq] at h
  exact h.not_ge (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr he))
    (sub_nonneg.mpr hl))

/-- A positive determinant above the zero-angle score certifies a strict
upper bound over the whole terminal line. -/
theorem upper_test {θ m : ℝ} (ha : score β γ 0 ≤ m) (h : 0 < test β γ θ m) :
    peak β γ < m := by
  by_contra! he
  have hl : offset β γ - ‖vector β γ‖ ≤ m := by
    rw [at_zero] at ha
    linarith only [ha,(abs_le.mp (Complex.abs_re_le_norm (vector β γ))).1]
  rw [test_eq] at h
  exact h.not_ge (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr he)) (sub_nonneg.mpr hl))

end Terminal

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
