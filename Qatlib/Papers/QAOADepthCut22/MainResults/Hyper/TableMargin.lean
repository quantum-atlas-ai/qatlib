/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.RowEnclosure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# A sufficient center-row enclosure for Table 4

The two lists below specify a small certificate for an independent
interval evaluation. The formal proof assumes the 22 component
inequalities explicitly. Neither those inequalities nor a global
optimum for the printed angles are inferred from the rounded Table 1.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Padding

open Definitions Message

/-- Seven-place real component targets for the eleven positive indices. -/
def xTarget (i : Fin 11) : ℝ :=
  (![-292635, 879105, 1918482, 2711017, 3408709, 4335027,
    5705215, 7266811, 8591950, 9452378, 9876068] i : ℤ) / (10000000:ℝ)

/-- Seven-place imaginary component targets in the same index order. -/
def yTarget (i : Fin 11) : ℝ :=
  -(![1235330, 1549588, 1501611, 1321102, 1362794, 1684063,
    1969398, 1863127, 1362840, 744105, 255362] i : ℕ) / (10000000:ℝ)

/-- Explicit external verification task for the center row in Eq. (3.10).
Both coordinates must be certified for each index at the printed angles. -/
def rowEnclosed : Prop :=
  ∀ i, |(G tableBeta tableGamma 11 (middle 11) (left i)).re - xTarget i| ≤ 1/10000000 ∧
    |(G tableBeta tableGamma 11 (middle 11) (left i)).im - yTarget i| ≤ 1/10000000

private theorem bounded (i : Fin 11) :
    |tableGamma i| ≤ 1 ∧ |xTarget i| ≤ 1 ∧ |yTarget i| ≤ 1 := by
  fin_cases i <;> norm_num [tableGamma, xTarget, yTarget]

/-- Exact rational readout of the proposed row targets. -/
theorem target_value :
    estimate tableGamma xTarget yTarget = 20025001254309043/31250000000000000 := by
  norm_num [estimate, Fin.sum_univ_succ, tableGamma, xTarget, yTarget]

/-- The entrywise enclosure controls both sides tightly enough to
validate four-digit rounding and to use the large-degree transfer. -/
theorem table_margin (h : rowEnclosed) :
    64079/100000 ≤ (nuPInf tableBeta tableGamma).re ∧
    (nuPInf tableBeta tableGamma).re ≤ 64081/100000 := by
  have hc := readout_error tableBeta tableGamma xTarget yTarget
    (show (1:ℝ)/10000000 ≤ 1 by norm_num) bounded (fun i => by
      rw [center_eq]
      exact h i)
  rw [target_value, abs_le] at hc
  constructor <;> linarith only [hc.1,hc.2]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Padding
