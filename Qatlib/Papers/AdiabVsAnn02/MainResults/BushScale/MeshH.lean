/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.GridData

@[expose] public section

/-!
# Rational spectral certificates for panels 43 through 48
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

variable {n : ℕ}

namespace NumericBush

/-- Strict signs and interpolation margins on panels 43 through 45. -/
theorem span43 :
    chain ⟨35667312640,1562547937879,1581359004835,571⟩ ⟨34359869440,1759443869773,1770120024941,541⟩
      [⟨⟨34621358080,1724292154161,1736762261093,549⟩,1742138532695,601⟩,
       ⟨⟨35144335360,1647562209922,1663406863401,561⟩,1686986816879,601⟩,
       ⟨⟨35667312640,1562547937879,1581359004835,571⟩,1606065170730,601⟩] = true := by
  decide +kernel

/-- Strict signs and interpolation margins on panels 46 through 48. -/
theorem span46 :
    chain ⟨37759221760,1148140920509,1176573577412,591⟩ ⟨35667312640,1562547937879,1581359004835,571⟩
      [⟨⟨36190289920,1469670756764,1491154857216,577⟩,1517064862930,601⟩,
       ⟨⟨36713267200,1369366041937,1393311295010,583⟩,1420420000341,601⟩,
       ⟨⟨37759221760,1148140920509,1176573577412,591⟩,1262056000352,601⟩] = true := by
  decide +kernel

end NumericBush

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
