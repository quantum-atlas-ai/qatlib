module

public import Qatlib.Papers.RandMeasRev23.MainResults.LocalPurity

import Mathlib.Tactic.NormNum

/-!
# Consumption of the paired-readout purity identity

The finite law keeps the same sampled product basis for the two
measurements contributing to the signed Hamming estimate.
-/

public section

namespace QatlibTests.RandMeasLocalPurity

open Qatlib.Papers.RandMeasRev23.MainResults.LocalPurity

set_option autoImplicit false

/-- Use the qubit purity certificate from a separate ordinary module. -/
theorem use_same_setting_purity : SameSettingPurity :=
  proves_same_setting_purity

/-- For the zero qubit, the probabilities of output zero at X, Y and Z are
one half, one half and one. The Hamming score is two on equality and minus
one on inequality. Redrawing the basis for each shot changes the mean. -/
theorem zero_qubit_redrawn_basis :
    3 * (((1/2 : ℝ) + 1/2 + 1) / 3) - 1 = 1 ∧
    3 * (((1/2 + 1/2 + 1) / 3 : ℝ)^2 + ((1/2 + 1/2 + 0) / 3)^2) - 1 =
      2/3 := by norm_num

/-- On the deterministic two-qubit zero-state readout, the ordered sum is
one, while the printed sector expansion evaluates to two. -/
theorem zero_pair_printed_expansion :
    (1 : ℝ)^2 + 0^2 + 0^2 + 0^2
      - (1*0 + 1*0 + 0*0 + 0*0) + (1*0 + 0*0)/2 = 1 ∧
    (9/8 : ℝ)*1^2 + (3/8)*(1^2 + 1^2) + (1/8)*1^2 = 2 := by norm_num

end QatlibTests.RandMeasLocalPurity
