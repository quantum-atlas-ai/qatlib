/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A two-point entropy estimate

The smaller magnitude varies from zero to the larger one. The
derivative of the difference has a fixed sign because the first
three Taylor terms of the exponential already suffice.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Entropy

/-- Continuous integrand, with zero value at zero. -/
def phi (u : ℝ) := u * Real.log u

private def gap (y x : ℝ) :=
  (x-y)^2 - phi (x^2) - phi (y^2) + 2*phi ((x^2+y^2)/2)

private theorem derivative (y x : ℝ) (hx : 0 < x) :
    HasDerivAt (gap y)
      (2*(x-y)+2*x*(Real.log ((x^2+y^2)/2) - Real.log (x^2))) x := by
  have hs : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
    simpa using! (hasDerivAt_id' x).pow 2
  have hm := (hs.add_const (y^2)).div_const (2:ℝ)
  have ha := (Real.hasDerivAt_mul_log (by positivity : x^2 ≠ 0)).comp_of_eq x hs rfl
  have hb := (Real.hasDerivAt_mul_log (by positivity : (x^2+y^2)/2 ≠ 0)).comp_of_eq x hm rfl
  have hc := (((((hasDerivAt_id' x).sub_const y).pow 2).sub ha).sub_const (phi (y^2))).add
    (hb.const_mul 2)
  convert hc using 1
  · rfl
  ring

private theorem sign (y x : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    2*(x-y)+2*x*(Real.log ((x^2+y^2)/2) - Real.log (x^2)) ≤ 0 := by
  have hn : 0 ≤ y/x-1 := sub_nonneg.mpr ((one_le_div hx).mpr hxy)
  have he := Real.sum_le_exp_of_nonneg hn 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hl : Real.log ((x^2+y^2)/2) - Real.log (x^2) ≤ y/x - 1 := by
    rw [← Real.log_div (by positivity) (by positivity),Real.log_le_iff_le_exp (by positivity)]
    refine le_trans (le_of_eq ?_) he
    field_simp
    ring
  have ht := mul_le_mul_of_nonneg_left hl hx.le
  rw [mul_sub x (y/x),mul_div_cancel₀ _ hx.ne'] at ht
  linarith

private theorem ordered (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : 0 ≤ gap y x := by
  have h : AntitoneOn (gap y) (Set.Icc 0 y) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t =>
      2*(t-y)+2*t*(Real.log ((t^2+y^2)/2) - Real.log (t^2))) (convex_Icc _ _)
    · suffices Continuous (gap y) from this.continuousOn
      unfold gap phi
      fun_prop
    · rw [interior_Icc]
      exact fun t ht => (derivative y t ht.1).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun t ht => sign y t ht.1 ht.2.le
  have he : gap y y = 0 := by
    rw [gap,show (y^2+y^2)/2 = y^2 by ring]
    ring
  exact he.ge.trans (h ⟨hx,hxy⟩ ⟨hx.trans hxy,le_rfl⟩ hxy)

/-- Two-point logarithmic Sobolev inequality with its sharp constant. -/
theorem two_point (x y : ℝ) :
    (phi (x^2) + phi (y^2))/2 ≤ phi ((x^2+y^2)/2) + (x-y)^2/2 := by
  have h : 0 ≤ gap |y| |x| := by
    rcases le_total |x| |y| with hl|hl
    · exact ordered _ _ (abs_nonneg _) hl
    · have he : gap |y| |x| = gap |x| |y| := by
        unfold gap
        rw [add_comm (|y|^2)]
        ring
      exact (ordered _ _ (abs_nonneg _) hl).trans_eq he.symm
  simp only [gap,sq_abs] at h
  have he := le_abs_self (x*y)
  rw [abs_mul] at he
  linarith only [h,he,sq_abs x,sq_abs y]

end Qatlib.Papers.QAOACSP16.MainResults.Entropy
