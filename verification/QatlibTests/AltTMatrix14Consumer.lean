module

import Qatlib.Papers.AltTMatrix14.MainResults.ChartDiscrepancies

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.AltTMatrix14.MainResults

/-- An ordinary consumer extracts the mismatch for the normalized Form C matrix. -/
example : chartNorm (chartGram (chartC 1 0 1)) ≠ chartNorm (printedC 1 0 1) :=
  chartC_witness.1

/-- An ordinary consumer checks the Form D mismatch and both denominators. -/
example : chartNorm (chartGram (chartD 1 0 1)) ≠ chartNorm (printedD 1 0 1) ∧
    chartTrace (chartGram (chartD 1 0 1)) = 2 ∧ chartTrace (printedD 1 0 1) = 2 :=
  chartD_witness

/-- An ordinary consumer rules out the diagonal printed for the Form D pole. -/
example : chartNorm (chartGram (chartD 1 0 0)) ≠ ⟨0, 0, 0, 1⟩ :=
  chartD_pole.2.2
