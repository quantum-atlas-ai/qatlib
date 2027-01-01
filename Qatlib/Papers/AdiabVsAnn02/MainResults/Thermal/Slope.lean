/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The finite correction to the forward and reverse energy slopes

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

open Annealing

/-- Derivative of the scaled cubic cost. -/
def gradient (x : ℝ) := 12-40*x+28*x^2

/-- The two finite corrections to the rightward exponent are kept
explicit, in particular at weights moving with n. -/
theorem rise_eq (ha : 0 < a) (hn : 0 < n) (i : ℕ) :
    rise a n i = (gradient (fraction n i)+(52*fraction n i-36)/n+24/(n:ℝ)^2)/a := by
  rw [rise,cost_difference,bath,gradient,fraction]
  push_cast
  field_simp
  ring

/-- On a leftward edge the order n⁻² term cancels exactly. -/
theorem fall_eq (ha : 0 < a) (hn : 0 < n) (hi : 0 < i) :
    rise a n (i-1) = (gradient (fraction n i)+4*(1-fraction n i)/n)/a := by
  rw [rise_eq ha hn,gradient,gradient,fraction,fraction,Nat.cast_sub hi,Nat.cast_one]
  field_simp
  ring

/-- The limiting acceptance comparison at a fixed scaled weight. -/
theorem compare_limit (ha : 0 < a) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    x*min 1 (exp (gradient x/a)) < (1-x)*min 1 (exp (-(gradient x/a))) ↔
      slope a x < 0 := by
  have hu := hx.1
  have hv := sub_pos.mpr hx.2
  have he : min 1 (exp (-(gradient x/a))) =
      exp (-(gradient x/a))*min 1 (exp (gradient x/a)) := by
    rw [mul_min_of_nonneg _ _ (exp_pos _).le,mul_one,← exp_add,neg_add_cancel,exp_zero,min_comm]
  rw [he,← mul_assoc,mul_lt_mul_iff_left₀ (lt_min one_pos (exp_pos _))]
  rw [← log_lt_log_iff hu (mul_pos hv (exp_pos _)),log_mul hv.ne' (exp_pos _).ne',log_exp]
  rw [← sub_lt_iff_lt_add',lt_neg,div_lt_iff₀ ha]
  unfold slope gradient
  constructor <;> intro h <;> linarith only [h]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
