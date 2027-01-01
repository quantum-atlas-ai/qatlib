/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Value3
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Value5
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Value7
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The four-place action values reported after Eq. (26)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real

open Triple

variable {s θ φ : ℝ}

/-- The value printed for q = 3 lies within half a unit of the fourth place. -/
theorem three_places (h : Wells 3 s θ φ) :
    |instantonAction 3 s θ φ-0.2015| < 0.00005 := by
  rw [abs_lt]
  constructor <;> linarith only [(action3 h).1,(action3 h).2]

/-- The same holds for q = 5. -/
theorem five_places (h : Wells 5 s θ φ) :
    |instantonAction 5 s θ φ-0.4946| < 0.00005 := by
  rw [abs_lt]
  constructor <;> linarith only [(action5 h).1,(action5 h).2]

/-- At q = 7 dropping all digits after the fourth agrees with the paper.
Rounding to nearest gives 0.7009. -/
theorem seven_places (h : Wells 7 s θ φ) :
    0.00005 < instantonAction 7 s θ φ-0.7008 ∧
      instantonAction 7 s θ φ-0.7008 < 0.0001 ∧
      |instantonAction 7 s θ φ-0.7009| < 0.00005 := by
  rw [abs_lt]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [(action7 h).1,(action7 h).2]

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
