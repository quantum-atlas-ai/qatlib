/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ShorElliptic03.MainResults.ExactOrderReadout

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.ShorElliptic03.MainResults

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

example : decodeFrequency (0 : ZMod 5) 0 = none := rfl

example : decodeFrequency (2 : ZMod 5) 1 = some 3 := by
  have h : (3 : ZMod 5) * 2 = 1 := by decide
  rw [← h]
  exact decodeFrequency_eq_of_line 3 2 (by decide)

example (d c : ZMod 5) :
    (∑ a, ∑ b, if decodeFrequency a b = some d then fiberFourierWeight d c a b else 0) =
      1 - 1 / ((5 : ℕ) : ℝ) :=
  exact_order_dlog_success d c

example (W : WeierstrassCurve.Affine (ZMod 5)) (P Q : W.Point) (hP : addOrderOf P = 5)
    (d c : ZMod 5) (hQ : Q = d.val • P) :
    (∑ a, ∑ b, if decodeFrequency a b = some d then
      ‖curveFourierAmplitude W P Q c a b‖ ^ 2 else 0) = 1 - 1 / ((5 : ℕ) : ℝ) :=
  exact_order_curve_dlog_success W P Q hP d c hQ
