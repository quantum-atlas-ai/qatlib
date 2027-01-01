/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Asymptotic.Harmonic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The finite accuracy claim after the reciprocal-sine asymptotic
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Asymptotic

open scoped Classical
open Real (sqrt pi)

open Finset hiding pi
open Real (sin cos log eulerMascheroniConstant)

variable {n k j : ℕ}


theorem sine_three : sinSum 3 = 5/3 := by
  have he : oddIdx 3 = ({1,3,5} : Finset (Idx 3)) := by decide +kernel
  have h₁ : (1 : Idx 3).val = 1 := by decide
  have h₃ : (3 : Idx 3).val = 3 := by decide
  have h₅ : (5 : Idx 3).val = 5 := by decide
  rw [sinSum, he, sum_insert (by decide : (1:Idx 3) ∉ ({3,5}:Finset (Idx 3))),
    sum_pair (by decide : (3:Idx 3) ≠ 5), h₁, h₃, h₅]
  push_cast
  rw [show pi*5/(2*3) = pi-pi/6 by ring, Real.sin_pi_sub,
    show pi*3/(2*3) = pi/2 by ring, Real.sin_pi_div_two,
    show pi*1/(2*3) = pi/6 by ring, Real.sin_pi_div_six]
  norm_num

/-- With the leading expression printed in (2.30) and relative error
measured against the exact sum, the accuracy at N=3 is worse than 1/1000. -/
theorem error_three : 1/1000 < |sinSum 3 - approximation 3| / sinSum 3 := by
  rw [sine_three, lt_div_iff₀ (by norm_num : (0:ℝ) < 5/3)]
  exact lt_of_lt_of_le (by linarith only [approximation_three]) (le_abs_self _)

theorem not_one_per_thousand :
    ¬ |sinSum 3 - approximation 3| ≤ sinSum 3 / 1000 := by
  rw [sine_three]
  linarith only [le_abs_self (5/3 - approximation 3), approximation_three]

end Qatlib.Papers.OrderedInsert99.MainResults.Asymptotic
