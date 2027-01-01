/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Bracket
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Rational bounds on the stationary value

The reciprocal damping decreases on the bracket. Its reciprocal and
the squared mixer cosine increase, while the polynomial decreases.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

namespace Shape

variable (F : Shape)

/-- Lower endpoint estimate for the squared, rescaled response. -/
def floorPeak (l u : ℝ) := F.T l * l * F.Y l ^ (F.k+1) * F.A u ^ 2

/-- Upper endpoint estimate for the squared, rescaled response. -/
def ceilPeak (l u : ℝ) := F.T u * u * F.Y u ^ (F.k+1) * F.A l ^ 2

namespace Bracket

variable {F} {l u z w : ℝ} (B : F.Bracket l u) (h : F.Valid)
include B h

/-- The damping is positive at each endpoint. -/
theorem T_pos (hz : z ∈ Set.Icc l u) : 0 < F.T z := one_div_pos.mpr (B.u_pos h hz)

/-- The candidate squared cosine is positive throughout the bracket. -/
theorem Y_pos (hz : z ∈ Set.Icc l u) : 0 < F.Y z := by
  have hs := sensitivity_nonneg h (B.pos.le.trans hz.1) (hz.2.trans B.inside)
  have hr : 0 ≤ F.elasticity z := div_nonneg hs (B.A_pos h hz).le
  exact sub_pos.mpr ((div_lt_one F.q_pos).mpr ((sub_le_self _ hr).trans_lt (more h)))

/-- The reciprocal damping decreases throughout this interval. -/
theorem antitone (hz : z ∈ Set.Icc l u) (hw : w ∈ Set.Icc l u) (he : z ≤ w) :
    F.u w ≤ F.u z :=
  u_antitone h (B.pos.le.trans hz.1) he (hw.2.trans B.inside) (B.A_pos h hw)

/-- The damping itself increases. -/
theorem T_mono (hz : z ∈ Set.Icc l u) (hw : w ∈ Set.Icc l u) (he : z ≤ w) :
    F.T z ≤ F.T w :=
  one_div_le_one_div_of_le (B.u_pos h hw) (B.antitone h hz hw he)

/-- The squared mixer cosine increases. -/
theorem Y_mono (hz : z ∈ Set.Icc l u) (hw : w ∈ Set.Icc l u) (he : z ≤ w) :
    F.Y z ≤ F.Y w :=
  sub_le_sub_left (div_le_div_of_nonneg_right (B.antitone h hz hw he) F.q_pos.le) _

/-- Both certified endpoint estimates hold at any candidate in the bracket. -/
theorem enclosure (hz : z ∈ Set.Icc l u) :
    F.floorPeak l u ≤ F.peak z ∧ F.peak z ≤ F.ceilPeak l u := by
  have hl := Set.left_mem_Icc.mpr B.ordered
  have hu := Set.right_mem_Icc.mpr B.ordered
  have hp := B.pos
  have hpz := B.pos.trans_le hz.1
  have hpu := B.pos.trans_le B.ordered
  have ht := B.T_pos h hl
  have hx := B.T_pos h hz
  have hw := B.T_pos h hu
  have hyl := B.Y_pos h hl
  have hyz := B.Y_pos h hz
  have hyu := B.Y_pos h hu
  have hau := B.poly
  have haz := B.A_pos h hz
  have hal := B.A_pos h hl
  unfold peak floorPeak ceilPeak
  constructor
  · gcongr
    · exact B.T_mono h hl hz hz.1
    · exact hz.1
    · exact B.Y_mono h hl hz hz.1
    · exact decreasing h hz.2 B.inside
  · gcongr
    · exact B.T_mono h hz hu hz.2
    · exact hz.2
    · exact B.Y_mono h hz hu hz.2
    · exact decreasing h hz.1 (hz.2.trans B.inside)

end Bracket
end Shape

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
