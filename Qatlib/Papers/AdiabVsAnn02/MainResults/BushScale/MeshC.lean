/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.GridData

@[expose] public section

/-!
# Rational spectral certificates for panels 13 through 18
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

variable {n : ℕ}

namespace NumericBush

/-- Strict signs and interpolation margins on panels 13 through 15. -/
theorem span13 :
    chain ⟨30913658880,2072030092475,2086935661866,467⟩ ⟨28293857280,2191315095539,2213560027391,445⟩
      [⟨⟨29341777920,2153721875234,2173124577758,453⟩,2174126386020,557⟩,
       ⟨⟨30389698560,2102803930863,2119245192836,463⟩,2129988838231,565⟩,
       ⟨⟨30913658880,2072030092475,2086935661866,467⟩,2087874854896,571⟩] = true := by
  decide +kernel

/-- Strict signs and interpolation margins on panels 16 through 18. -/
theorem span16 :
    chain ⟨32485539840,1956430579161,1966514244736,487⟩ ⟨30913658880,2072030092475,2086935661866,467⟩
      [⟨⟨31437619200,2037511008888,2050839195508,473⟩,2055249471931,575⟩,
       ⟨⟨31961579520,1999059680382,2010771181590,479⟩,2018790318454,581⟩,
       ⟨⟨32485539840,1956430579161,1966514244736,487⟩,1978286489159,585⟩] = true := by
  decide +kernel

end NumericBush

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
