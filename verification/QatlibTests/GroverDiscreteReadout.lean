/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.GroverArbAmp98.MainResults.DiscreteReadout
import Mathlib.Tactic.NormNum

/-!
# Integer Grover readout consumer

Checks the same-orbit success and iteration bounds and evaluates rational rounding at a tie.
-/

set_option warningAsError true

namespace QatlibTests.GroverDiscreteReadout

open Qatlib.Papers.GroverArbAmp98.MainResults.Dynamics
open Qatlib.Papers.GroverArbAmp98.MainResults

/-- The nearest-peak bound is available to a module consumer on the source orbit. -/
theorem near_peak {r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) (x : Amps r m) :
    let t := roundedPeakIterations x
    Pmax x - (2 * (r : ℝ) / ((r + m : ℕ) : ℝ)) * DeltaP x ≤ probMarked (orbit x t) ∧
      (t : ℝ) ≤ Real.pi * Real.sqrt (((r + m : ℕ) : ℝ) / (r : ℝ)) / Real.sqrt 2 + 1 / 2 :=
  rounded_peak_success_and_iterations hr hrm x

/-- Rational rounding gives an executable count and rounds half steps upward. -/
def tieCount : ℕ := roundRationalIterations (5 / 2)

/-- The executable half-step example uses three Grover iterations. -/
theorem tie_count : tieCount = 3 := by
  unfold tieCount roundRationalIterations
  change (⌊(5 / 2 + 1 / 2 : ℚ)⌋ : ℤ).toNat = 3
  rw [show (5 / 2 + 1 / 2 : ℚ) = (3 : ℤ) by norm_num, Int.floor_intCast]
  rfl

end QatlibTests.GroverDiscreteReadout
