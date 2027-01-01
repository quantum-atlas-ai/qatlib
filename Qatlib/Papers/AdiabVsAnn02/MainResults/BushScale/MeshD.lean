/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.GridData

@[expose] public section

/-!
# Rational spectral certificates for panels 19 through 24
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

variable {n : ℕ}

namespace NumericBush

/-- Strict signs and interpolation margins on panels 19 through 21. -/
theorem span19 :
    chain ⟨33140490240,1896654860369,1904923882898,499⟩ ⟨32485539840,1956430579161,1966514244736,487⟩
      [⟨⟨32747520000,1933439466398,1942737472456,491⟩,1945080881857,589⟩,
       ⟨⟨33009500160,1909239844942,1917819367615,497⟩,1921496459232,591⟩,
       ⟨⟨33140490240,1896654860369,1904923882898,499⟩,1902989447091,593⟩] = true := by
  decide +kernel

/-- Strict signs and interpolation margins on panels 22 through 24. -/
theorem span22 :
    chain ⟨33402470400,1870423169892,1878249895807,507⟩ ⟨33140490240,1896654860369,1904923882898,499⟩
      [⟨⟨33271480320,1883723339013,1891734405558,503⟩,1890233701902,595⟩,
       ⟨⟨33336975360,1877120879206,1885029059246,505⟩,1880433812258,595⟩,
       ⟨⟨33402470400,1870423169892,1878249895807,507⟩,1873784137675,597⟩] = true := by
  decide +kernel

end NumericBush

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
