/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Distance
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Refinement
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Digits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The optimized last angle retains the printed digits

All other coordinates remain equal to the exact decimals in Table 4.
Both the optimized coefficient and its last mixer agree with the
authors' displayed digits, despite a strictly positive improvement.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

open Definitions Ternary Hyper.Padding

namespace Terminal

private theorem size : 0.008 ≤ ‖vector (Fin.init tableBeta) tableGamma‖ := by
  have h : Replayed Printed.table tableBeta tableGamma := ⟨Printed.angles,Printed.replay⟩
  have hz := (h.start_holds.bounds 0 6245 10000
    (by decide) (by decide +kernel) (by decide +kernel)).2
  norm_num at hz
  linarith only [amplitude (Fin.init tableBeta) tableGamma,eleventh_peak.1,hz]

private theorem supplied_eq :
    score (Fin.init tableBeta) tableGamma 0.0788 = (nuPInf tableBeta tableGamma).re := by
  have h : tableBeta (Fin.last 10) = 0.0788 := by
    change ((788:ℕ) : ℝ) / 10000 = _
    norm_num
  rw [score,← h,append,Fin.snoc_init_self]

/-- A globally optimal final mixer inside the same rounding cell, with
all twenty-one remaining coordinates kept at their printed settings. -/
theorem eleventh_same_cell :
    ∃ θ : ℝ, Shape.rounded θ 788 ∧
      (nuPInf tableBeta tableGamma).re < score (Fin.init tableBeta) tableGamma θ ∧
      Shape.rounded (score (Fin.init tableBeta) tableGamma θ) 6408 ∧
      ∀ φ : ℝ, score (Fin.init tableBeta) tableGamma φ ≤
        score (Fin.init tableBeta) tableGamma θ := by
  obtain ⟨θ,hθ,hd⟩ := nearby (Fin.init tableBeta) tableGamma 0.0788
  rw [supplied_eq] at hd
  have hc : (0.0788 - θ)^2 < (0.00005 : ℝ)^2 := by
    have hh := mul_le_mul_of_nonneg_right size (sq_nonneg (0.0788-θ))
    linarith only [eleventh_gain.2,hd,hh]
  have hb := abs_lt_of_sq_lt_sq' hc (by norm_num)
  refine ⟨θ,?_,?_⟩
  · apply Shape.cell
    · norm_num [Shape.low]
      linarith only [hb]
    · norm_num [Shape.high]
      linarith only [hb]
  rw [hθ]
  refine ⟨by linarith only [eleventh_gain.1],?_,upper _ _⟩
  apply Shape.cell
  · norm_num [Shape.low]
    linarith only [eleventh_peak.1]
  · norm_num [Shape.high]
    linarith only [eleventh_peak.2]

end Terminal

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
