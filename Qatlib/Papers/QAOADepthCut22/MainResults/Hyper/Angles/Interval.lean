/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Bounds
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Maximum
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# An exact global coefficient and two rational endpoint tests
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

open Sampling
namespace Shape

/-- Certificate of one first-layer entry. Both the unoptimized
two-angle function and its supremum are recorded. -/
def Verified (F : Shape) [NeZero F.k] (l u x y : ℝ) : Prop :=
  ∃ z ∈ Set.Icc l u, F.Root z ∧
    IsGreatest (Set.range (fun a : ℝ × ℝ => F.value a.1 a.2)) (F.optimum z) ∧
    F.value (F.mixer z) (F.phase z) = F.optimum z ∧
    best F.k 1 = F.optimum z ∧
    x ≤ best F.k 1 ∧ best F.k 1 < y

/-- A root bracket, a lobe comparison and two rational inequalities
certify a global optimum in the given numerical interval. -/
theorem verify {F : Shape} [NeZero F.k] {l u x y : ℝ}
    (h : F.Valid) (B : F.Bracket l u)
    (ho : (1+F.Z)*(4/27) ≤ F.Z * F.floorPeak l u)
    (hx : 2*F.q*x^2 ≤ F.floorPeak l u)
    (hy : F.ceilPeak l u < 2*F.q*y^2) (hpos : 0 < y) :
    F.Verified l u x y := by
  obtain ⟨z,hz,r⟩ := B.root h
  have hb := B.enclosure h hz
  have h₁ := ho.trans (mul_le_mul_of_nonneg_left hb.1 h.zpos.le)
  have h₂ := r.best_eq h h₁
  refine ⟨z,hz,r,r.greatest h h₁,r.attained h,h₂,?_⟩
  rw [h₂,optimum]
  have hq : 0 < 2*F.q := mul_pos two_pos F.q_pos
  exact ⟨Real.le_sqrt_of_sq_le ((le_div_iff₀' hq).mpr (hx.trans hb.1)),
    (Real.sqrt_lt' hpos).mpr ((div_lt_iff₀' hq).mpr (hb.2.trans_lt hy))⟩

end Shape

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
