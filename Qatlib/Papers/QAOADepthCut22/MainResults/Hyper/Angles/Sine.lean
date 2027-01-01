/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Interval
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A small rational enclosure for the reported mixer angles

The two endpoint tests use the same analytic Taylor bound on the
imaginary part of a complex exponential.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

namespace Shape

/-- Real odd part of the degree-nine exponential polynomial. -/
def sine (x : ℝ) := x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880

/-- Absolute remainder used in the small-angle tests. -/
def err : ℝ := 1/3000000

private theorem projection (x : ℝ) (j : ℕ) :
    (((x:ℂ)*Complex.I)^j / (j.factorial:ℂ)).im =
      x^j * (Complex.I^j).im / (j.factorial:ℝ) := by
  rw [mul_pow,← Complex.ofReal_pow,← Complex.ofReal_natCast,Complex.div_ofReal_im]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

private theorem imaginary (x : ℝ) :
    (∑ j ∈ Finset.range 10, ((x:ℂ)*Complex.I)^j / (j.factorial:ℂ)).im =
      sine x := by
  rw [Complex.im_sum]
  simp only [projection,Finset.sum_range_succ,Finset.sum_range_zero]
  norm_num [sine,Nat.factorial,pow_succ,Complex.mul_im,Complex.mul_re]
  ring

/-- Uniform bound for real inputs of magnitude at most one. -/
theorem sine_bound {x : ℝ} (hx : |x| ≤ 1) :
    sine x - err ≤ Real.sin x ∧ Real.sin x ≤ sine x + err := by
  have hz : ‖(x:ℂ)*Complex.I‖ ≤ 1 := by simpa using hx
  have hb := Complex.exp_bound hz (by decide : 0 < 10)
  have he := (Complex.abs_im_le_norm _).trans hb
  rw [Complex.sub_im,Complex.exp_ofReal_mul_I_im,imaginary] at he
  have H : |Real.sin x - sine x| ≤ err := by
    refine he.trans ?_
    refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hz)).trans ?_
    norm_num [err,Nat.factorial]
  exact ⟨by linarith only [(abs_le.mp H).1],by linarith only [(abs_le.mp H).2]⟩

end Shape

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
