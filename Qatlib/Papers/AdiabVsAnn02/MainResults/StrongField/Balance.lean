/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Compressed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cancellation of the single-site transitions in the two selected frames
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Real Matrix Finset BushGap Tunneling Coherent

variable {n : ℕ} {d s : ℝ}

namespace Frame
variable (F : Frame d s)

/-- Longitudinal leaf bias at the selected root occupation. -/
theorem leaf_bias : s*(1-F.Q)/2 = F.L*F.P := by
  linarith only [congrArg (· * (1-F.Q)) F.longitudinal,congrArg (F.L * ·) F.response]

/-- Longitudinal root bias per leaf at the selected ordinary occupation. -/
theorem root_bias : s*(1-F.P)/2 = F.R*F.Q := by
  unfold R
  rw [← F.leaf_transverse]
  linarith only [congrArg (· * (1-F.P)) F.longitudinal,congrArg (F.L * ·) F.back]

/-- The normalized transverse root component has the physical multiplier. -/
theorem scaled_root : (1-s)*d = F.R*F.h := by
  unfold R
  rw [mul_assoc,F.root_transverse]

/-- The ordinary one-site diagonal coefficient is exactly L. -/
theorem leaf_diag : (1-s)*F.r+s*(1-F.Q)/2*F.P = F.L := by
  rw [F.leaf_bias,← F.leaf_transverse]
  linarith only [congrArg (F.L * ·) F.leaf_unit]

/-- The root one-site diagonal coefficient per leaf is exactly R. -/
theorem root_diag : (1-s)*d*F.h+s*(1-F.P)/2*F.Q = F.R := by
  rw [F.root_bias,F.scaled_root]
  linarith only [congrArg (F.R * ·) F.root_unit]

/-- There is no transition changing just a leaf at the selected root state. -/
theorem cancel_leaf : s*F.r*(1-F.Q)/2 = (1-s)*F.P := by
  linarith only [congrArg (· * F.r) F.leaf_bias,congrArg (· * F.P) F.leaf_transverse]

/-- The extensive part of the root transition vanishes exactly. -/
theorem cancel_root : s*(1-F.P)/2*F.h = (1-s)*d*F.Q := by
  rw [F.root_bias,F.scaled_root]
  ring

/-- Mixed transition between the two chains at neighboring levels. -/
theorem mixed : s*F.r*F.h/2 = 2*F.k := by
  unfold k
  linarith only [congrArg (· * F.r * F.h) F.longitudinal,
    congrArg (· * F.H * F.h) F.leaf_transverse]

/-- Neighboring transition at the excited root. -/
theorem excited : s*F.r*F.Q = 2*F.e := by
  unfold e
  linarith only [congrArg (· * F.r * F.Q) F.longitudinal,
    congrArg (· * F.H * F.Q) F.leaf_transverse]

/-- Fixed-level transition of the root per excitation. -/
theorem fixed_level : s*F.P*F.h = 2*F.b := by
  unfold b shift
  linarith only [congrArg (· * F.P * F.h) F.longitudinal]

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
