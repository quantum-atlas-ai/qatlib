/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Ratio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Derivative of the inverse hyperbolic cosine between wells
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real

namespace Cubic

variable {P : Cubic} {a b x : ℝ}

/-- Cancelling the two linear factors removes the apparent singularity
inside the barrier. Only open-interval differentiation is used here. -/
theorem phase_deriv (hab : a < b) (ha : P.Contact a) (hb : P.Contact b)
    (hp : 0 < P.A) (hk : 0 < P.secant a b) (hx : 0 < arc x)
    (ht : x ∈ Set.Ioo a b) (hv : 0 ≤ P.value x) :
    HasDerivAt (fun t => arcosh (P.ratio t))
      (-P.quotient a b x/(2*arc x*P.radius a b x)) x := by
  have hy : pair a b x < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr ht.1) (sub_neg.mpr ht.2)
  have hz : 0 < -pair a b x*P.radius a b x/√(arc x) :=
    div_pos (mul_pos (neg_pos.mpr hy) (radius_pos hp hk x)) (sqrt_pos.mpr hx)
  have hr := (radius_pos hp hk x).ne'
  have hs := (sqrt_pos.mpr hx).ne'
  have hb' := strict hab ha hb hp hk hx ht hv
  have hu := (hasDerivAt_arcosh hb').comp x (P.ratio_deriv hx)
  rw [ratio_sq hab ha hb hp hk hx,sqrt_sq hz.le,numerator_eq hab ha hb x] at hu
  convert hu using 1
  · rfl
  have hh := hy.ne
  field_simp

end Cubic

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
