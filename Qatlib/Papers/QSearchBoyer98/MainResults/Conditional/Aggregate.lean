/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Conditional.Certificate
public import Qatlib.Papers.QSearchBoyer98.MainResults.Conditional.Potential
public import Qatlib.Papers.QSearchBoyer98.MainResults.Conditional.Dense
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Combining the past and future under the crossing condition
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Conditional

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}



open Real (sin cos)
variable {x y a r : ℝ}
variable {p : Parameters}

/-- At every truncation the conditional expectation is strictly below
the source total coefficient. The precritical bound is conditional too.
Neither assertion needs a three-halves allowance for the whole tail. -/
theorem aggregate {L : ℕ} (h : Crossing p L) (n : ℕ) :
    past p L < 3 ∧
      past p L + future p (min (nominal p L) p.cap) n < 9/2 := by
  have hh := ceiling h
  rcases le_total (scale p) 0.41 with hs|hs
  · have hp := past_sparse h hs
    have hf := reference_budget p hs _ h.1 hh n
    rw [one_mul] at hf
    constructor <;> linarith only [hp,hh,scale_pos p,hf]
  · have hp := past_dense h hs
    have ht := coarse p (le_min h.1 p.capped) n
    have hx : min (nominal p L) p.cap ≤ 1.2 := (min_le_left _ _).trans hh
    constructor <;> linarith only [hp,ht,hx]

end Qatlib.Papers.QSearchBoyer98.MainResults.Conditional
