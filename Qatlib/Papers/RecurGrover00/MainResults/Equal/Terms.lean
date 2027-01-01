/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Equal.Gates
public import Qatlib.Papers.RecurGrover00.MainResults.Equal.Root
public import Qatlib.Papers.RecurGrover00.MainResults.Modes.Actual

@[expose] public section

/-!
# An exact common-angle replacement for the leading modal terms in (4.15)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Equal

open Word Modes
open Real (pi sqrt sin cos)
variable {β w : ℝ}

/-- Equation (3.36) minus Eq. (3.37) is the initial marked mean. -/
theorem difference (hw : 0 < w) (hu : w < 1) (hs : 0 < sin (β/2)) (x y : ℂ) :
    z₁ β β w x y - z₂ β β w x y = x :=
  initial_first _ _ _ _ _ _ (distinct β hw hu (nontrivial hs))

/-- The sum of the two modes carries a correction proportional to the
initial marked mean. This term cannot be discarded for arbitrary inputs. -/
theorem sum (hw : 0 < w) (hu : w < 1) (hs : 0 < sin (β/2)) (x y : ℂ) :
    (radius β w : ℂ) * sqrt w * (z₁ β β w x y + z₂ β β w x y) =
      (cos (β/2):ℂ)*w*x + phase (-(β/2)) * (1-w) * y := by
  let u := z₁ β β w x y
  let v := z₂ β β w x y
  have hx : u-v = x := difference hw hu hs x y
  have hh : u * phase (plus β β w) - v * phase (minus β β w) =
      aa β β w*x + bb β w*y :=
    initial_step _ _ _ _ _ _ (distinct β hw hu (nontrivial hs))
  rw [plus_exact,minus_exact,marked β hw.le hu.le,off_diagonal,sine hw.le hu.le hs.le] at hh
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat] at hh
  have hq : -phase β * (2*Complex.I*sin (β/2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _))
      (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
        (by exact_mod_cast hs.ne'))
  apply mul_left_cancel₀ hq
  change _ * (_ * (u+v)) = _
  linear_combination hh + (phase β * cos (ω β β w)) * hx

end Qatlib.Papers.RecurGrover00.MainResults.Equal
