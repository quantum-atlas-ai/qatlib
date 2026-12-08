module

public import Qatlib.Papers.ElbenRandMeas19.MainResults.MeasuredHammingTarget

/-! # An ordinary consumer of the measured Hamming overlap -/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.MeasuredHammingAudit

open Qatlib.Papers.ElbenRandMeas19.MainResults.LocalKernel

/-- The measured two-state formula applies to the registered finite product-setting domain. -/
public theorem measured_overlap : MeasuredHammingOverlap := by
  intro S instS eqS n d D e hd μ U hU mom ρ σ hρ hσ
  exact measured_hamming_target e hd μ U hU mom ρ σ hρ hσ

end QatlibTests.MeasuredHammingAudit
