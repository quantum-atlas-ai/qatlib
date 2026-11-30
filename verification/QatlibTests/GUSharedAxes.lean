/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SeqQsdJeong26.Consistency.HarmonicScope
public import Qatlib.Papers.SeqQsdJeong26.TrineExample.GraphScope

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace QatlibTests.GUSharedAxes
open Qatlib.Foundations.DecisionRisk.HarmonicError

/-- Complete original source contract for `pairWeight_affine_identity`. -/
theorem pairWeight_affine_identity {c x y : ℝ} (hc : 0 ≤ c) (hc1 : c < 1)
    (hball : x^2+y^2 ≤ 1) :
    pairWeight (1+c*y+Real.sqrt (1-c^2)*x) (1+c*y-Real.sqrt (1-c^2)*x)
      -c^2/2-c*(2-c^2)*y/2 =
        (1-c^2)/(2*(1+c*y))*(1-x^2-c^2*y^2) := by
  exact Qatlib.Foundations.DecisionRisk.HarmonicError.pairWeight_affine_identity hc hc1 hball

/-- Complete original source contract for `pairWeight_affine_lower`. -/
theorem pairWeight_affine_lower {c x y : ℝ} (hc : 0 ≤ c) (hc1 : c < 1)
    (hball : x^2+y^2 ≤ 1) :
    c^2/2+c*(2-c^2)*y/2+(1-c)/2*(1-x^2-c^2*y^2) ≤
      pairWeight (1+c*y+Real.sqrt (1-c^2)*x) (1+c*y-Real.sqrt (1-c^2)*x) := by
  exact Qatlib.Foundations.DecisionRisk.HarmonicError.pairWeight_affine_lower hc hc1 hball

/-- Complete original source contract for `pairedAxesCost_lower`. -/
theorem pairedAxesCost_lower {c x y : ℝ} (hc : 0 ≤ c) (hc1 : c < 1)
    (hball : x^2+y^2 ≤ 1) :
    c^2+(1-c)/2*(1-c^2) ≤ pairedAxesCost c x y := by
  exact Qatlib.Foundations.DecisionRisk.HarmonicError.pairedAxesCost_lower hc hc1 hball

/-- Complete original source contract for `pairedAxesCost_strict`. -/
theorem pairedAxesCost_strict {c x y : ℝ} (hc : 0 ≤ c) (hc1 : c < 1)
    (hball : x^2+y^2 ≤ 1) : c^2 < pairedAxesCost c x y := by
  exact Qatlib.Foundations.DecisionRisk.HarmonicError.pairedAxesCost_strict hc hc1 hball

end QatlibTests.GUSharedAxes
