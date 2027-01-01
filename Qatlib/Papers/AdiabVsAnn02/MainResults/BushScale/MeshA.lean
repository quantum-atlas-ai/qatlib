/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.GridData

@[expose] public section

/-!
# Rational spectral certificates for panels 1 through 6
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

variable {n : ℕ}

namespace NumericBush

/-- Strict signs and interpolation margins on panels 1 through 3. -/
theorem span1 :
    chain ⟨12575047680,1570310774657,1628710084582,353⟩ ⟨0,-4,83886079996,300⟩
      [⟨⟨4191682560,600108427983,675600757731,315⟩,308470251337,427⟩,
       ⟨⟨8383365120,1127513710625,1194540772925,333⟩,873597647795,443⟩,
       ⟨⟨12575047680,1570310774657,1628710084582,353⟩,1360312049026,459⟩] = true := by
  decide +kernel

/-- Strict signs and interpolation margins on panels 4 through 6. -/
theorem span4 :
    chain ⟨18862571520,2044102766408,2089004393215,385⟩ ⟨12575047680,1570310774657,1628710084582,353⟩
      [⟨⟨14670888960,1755668261767,1809658707850,363⟩,1666191772522,473⟩,
       ⟨⟨16766730240,1914353043698,1963850273641,373⟩,1838480152156,483⟩,
       ⟨⟨18862571520,2044102766408,2089004393215,385⟩,1982996622745,493⟩] = true := by
  decide +kernel

end NumericBush

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
