module

import Qatlib.Papers.HarmMultiOtoc19.MainResults.SignConvention
import Mathlib.Tactic.NormNum

/-!
# Harmonic-chain OTOC sign regression

The ordinary import exposes a separated-site example for the sign distinction.
-/

set_option autoImplicit false

namespace QatlibTests.HarmonicOtocSign

open Qatlib.Papers.HarmMultiOtoc19.MainResults

/-- At unit Planck scale, the ring example has opposite signed scalar squares. -/
theorem separated_site_squares :
    let z := centralCoeff 1 (positionCoefficient (Real.pi / 3) 0 1)
    z * z = -(1 / 9 : ℂ) ∧ star z * z = (1 / 9 : ℂ) := by
  rw [nearest_neighbour_coeff]
  convert central_scalar_squares 1 (1 / 3) using 1 <;> norm_num

end QatlibTests.HarmonicOtocSign
