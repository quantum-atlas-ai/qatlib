/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Example.Counter
public import Qatlib.Papers.RecurGrover00.MainResults.Written.Closed

@[expose] public section

/-!
# Direct comparison with the pre-existing formula pmaxClosed
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Example

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt cos sin)
variable {w : ℝ}

/-- The library's expression for the leading part of (4.17), with actual
sector means and vanishing unmarked variance in this family. -/
def displayed (w : ℝ) : ℝ :=
  let x := k (reference w) input
  let y := l (reference w) input
  pmaxClosed (1-w) 0 ‖y‖ ‖x‖ (Written.relative (pi/2) x y) w

/-- The counterexample tests the original polar expression itself. -/
theorem displayed_eq (hw : 0 < w) (hu : w < 1) : displayed w = second w := by
  have he := total_energy _ _ (normalized_ref hw.le hu.le) normalized_input
  rw [no_bad hu,weight hw.le] at he
  symm
  unfold displayed second
  apply Written.original hw.le hu.le
  rw [mul_zero]
  exact he

/-- Arbitrarily small positive weights violate the proposed linear
bound on (4.17) on a marked readout at the indicated integer step. -/
theorem original_error (C δ : ℝ) (hc : 0 ≤ C) (hd : 0 < δ) :
    ∃ n : ℕ, 2 ≤ n ∧
      let w := chosen n
      0 < w ∧ w < δ ∧
      C*w < generalizedSuccess (pi/2) (pi/2) (reference w) input n - displayed w := by
  obtain ⟨n,hn,hp,hu,_,he⟩ := obstruction C δ hc hd
  have hl := (chosen_bounds hn).2.1
  refine ⟨n,hn,hp,hu,?_⟩
  rwa [readout,measured hp hl n (quarter_time hn),displayed_eq hp hl]

end Qatlib.Papers.RecurGrover00.MainResults.Example
