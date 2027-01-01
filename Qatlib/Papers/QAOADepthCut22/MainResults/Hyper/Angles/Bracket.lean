/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Values
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

@[expose] public section

/-!
# Existence of a stationary root by interval bracketing

All denominators stay positive by monotonicity on the chosen interval.
The two endpoint tests require the real exponential at rational inputs.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

namespace Shape

/-- A sign-changing interval for the scalar stationarity equation. -/
structure Bracket (F : Shape) (l u : ℝ) : Prop where
  /-- Positive lower endpoint. -/
  pos : 0 < l
  /-- Ordered endpoints. -/
  ordered : l ≤ u
  /-- Inclusion of the interval in the polynomial chart. -/
  inside : u ≤ F.Z
  /-- Positivity of the polynomial throughout the interval. -/
  poly : 0 < F.A u
  /-- Positivity of the reciprocal damping throughout the interval. -/
  denom : 0 < F.u u
  /-- Sign of the equation at the lower endpoint. -/
  first : F.equation l ≤ 0
  /-- Sign of the equation at the upper endpoint. -/
  last : 0 ≤ F.equation u

namespace Bracket

variable {F : Shape} {l u z : ℝ} (B : F.Bracket l u) (h : F.Valid)
include B h

/-- The polynomial is positive on the bracket. -/
theorem A_pos (hz : z ∈ Set.Icc l u) : 0 < F.A z :=
  B.poly.trans_le (decreasing h hz.2 B.inside)

/-- The reciprocal damping is positive on the bracket. -/
theorem u_pos (hz : z ∈ Set.Icc l u) : 0 < F.u z :=
  B.denom.trans_le (u_antitone h (B.pos.le.trans hz.1) hz.2 B.inside B.poly)

/-- No singularity is crossed in solving the equation. -/
theorem continuous : ContinuousOn F.equation (Set.Icc l u) := by
  have ha : ContinuousOn F.A (Set.Icc l u) := by unfold A;fun_prop
  have hs : ContinuousOn F.sensitivity (Set.Icc l u) := by unfold sensitivity;fun_prop
  have hu : ContinuousOn F.u (Set.Icc l u) :=
    continuousOn_const.sub (hs.div ha fun _ hz => (B.A_pos h hz).ne')
  have ht : ContinuousOn F.T (Set.Icc l u) :=
    continuousOn_const.div hu fun _ hz => (B.u_pos h hz).ne'
  exact ((continuousOn_id.mul (continuousOn_const.sub hu)).mul
    (Real.continuous_exp.comp_continuousOn ht)).sub hu

/-- A genuine stationary slope exists between the two endpoints. -/
theorem root : ∃ w ∈ Set.Icc l u, F.Root w := by
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc B.ordered (B.continuous h)
    (Set.mem_Icc.mpr ⟨B.first,B.last⟩)
  exact ⟨w,hw,B.pos.trans_le hw.1,hw.2.trans B.inside,B.A_pos h hw,B.u_pos h hw,he⟩

end Bracket
end Shape

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
