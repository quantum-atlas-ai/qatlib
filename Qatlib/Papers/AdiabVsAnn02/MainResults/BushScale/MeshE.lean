/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.GridData

@[expose] public section

/-!
# Rational spectral certificates for panels 25 through 30
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

variable {n : ℕ}

namespace NumericBush

/-- Strict signs and interpolation margins on panels 25 through 27. -/
theorem span25 :
    chain ⟨33500712960,1860190518362,1867942681850,509⟩ ⟨33402470400,1870423169892,1878249895807,507⟩
      [⟨⟨33435217920,1867037543437,1874832624969,507⟩,1868733466581,597⟩,
       ⟨⟨33467965440,1863626812294,1871396889552,509⟩,1865335344327,597⟩,
       ⟨⟨33500712960,1860190518362,1867942681850,509⟩,1861911889741,597⟩] = true := by
  decide +kernel

/-- Strict signs and interpolation margins on panels 28 through 30. -/
theorem span28 :
    chain ⟨33533460480,1856728193265,1864469988328,511⟩ ⟨33500712960,1860190518362,1867942681850,509⟩
      [⟨⟨33517086720,1858462639328,1866208646963,511⟩,1859327396010,597⟩,
       ⟨⟨33525273600,1857596240903,1865339895789,511⟩,1858029645808,597⟩,
       ⟨⟨33533460480,1856728193265,1864469988328,511⟩,1857162423711,597⟩] = true := by
  decide +kernel

end NumericBush

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
