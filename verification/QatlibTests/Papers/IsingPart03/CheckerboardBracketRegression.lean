/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.IsingPart03.MainResults.CheckerboardBracket

set_option warningAsError true

open Qatlib.Papers.IsingPart03.MainResults
open Qatlib.Papers.IsingPart03.MainResults

/-- The single-loop graph has zero binary incidence and satisfies the normalized source
partition identity at a complex weight. -/
theorem single_loop_ising_regression :
    let ends : Unit → Unit × Unit := fun _ => ((), ())
    let signs : Unit → ZMod 2 := fun _ => 1
    endpointIncidence ends () () = 0 ∧
      (1 / 2 : ℂ) * partition ends signs 1 Complex.I =
        qwgt (endpointIncidence ends) (dg signs) Complex.I 1 := by
  let ends : Unit → Unit × Unit := fun _ => ((), ())
  let signs : Unit → ZMod 2 := fun _ => 1
  exact ⟨endpoint_incidence_loop ends () rfl (),
    by simpa using endpoint_normalized_qwgt ends signs 1 Complex.I 1 (by simp)⟩

/-- A loop crossing always joins equal colors. Its contribution is present for both
colors of the single black region. -/
theorem single_loop_potts_regression (off on d : ℂ) :
    checkerboardPotts (fun _ : Unit => ((), ())) (fun _ => off) (fun _ => on) d =
      2 * (d * on + off) := by
  simp [checkerboardPotts, ZMod.card]
  ring

/-- For a single crossing at one black region, selecting the loop adds a smoothing circle.
The resulting bracket uses the same loop-aware enumerator and a nonzero prefactor. -/
theorem single_crossing_bracket_regression (A : ℂ) (hA : A ≠ 0)
    (hq : bracketCircle A ^ 2 = 2) :
    let ends : Unit → Unit × Unit := fun _ => ((), ())
    let signs : Unit → Bool := fun _ => false
    checkerboardScale A signs ≠ 0 ∧
      bracketCircle A ^ 2 *
        diagramBracket Finset.card (fun e => crossingOff A (signs e))
          (fun e => crossingOn A (signs e)) (bracketCircle A) =
        2 * checkerboardScale A signs *
          qwgt (endpointIncidence ends) (dg (fun e => crossingBit (signs e))) (bracketPhase A) 1 := by
  let ends : Unit → Unit × Unit := fun _ => ((), ())
  let signs : Unit → Bool := fun _ => false
  have h := checkerboard_normalized_bracket_qwgt ends signs
    (fun selected => selected.card + 1) A hA hq (by intro selected; omega) (by
      intro selected
      simp [selectedComponentCount]
      omega)
  exact ⟨checkerboard_scale_ne_zero A signs hA hq, by simpa using h⟩
