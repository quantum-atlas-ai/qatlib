/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.GridData

@[expose] public section

/-!
# Rational spectral certificates for panels 37 through 42
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

variable {n : ℕ}

namespace NumericBush

/-- Strict signs and interpolation margins on panels 37 through 39. -/
theorem span37 :
    chain ⟨33836892160,1823323384851,1831403254711,521⟩ ⟨33673461760,1841621304307,1849414399064,515⟩
      [⟨⟨33706147840,1838020492251,1845850195113,517⟩,1839824486003,599⟩,
       ⟨⟨33771520000,1830731605355,1838665123872,519⟩,1834390745463,599⟩,
       ⟨⟨33836892160,1823323384851,1831403254711,521⟩,1827042627563,599⟩] = true := by
  decide +kernel

/-- Strict signs and interpolation margins on panels 40 through 42. -/
theorem span40 :
    chain ⟨34359869440,1759443869773,1770120024941,541⟩ ⟨33836892160,1823323384851,1831403254711,521⟩
      [⟨⟨33967636480,1808135965306,1816640006528,527⟩,1815792497936,601⟩,
       ⟨⟨34098380800,1792436112481,1801533934512,531⟩,1800351215995,601⟩,
       ⟨⟨34359869440,1759443869773,1770120024941,541⟩,1776208422442,601⟩] = true := by
  decide +kernel

end NumericBush

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
