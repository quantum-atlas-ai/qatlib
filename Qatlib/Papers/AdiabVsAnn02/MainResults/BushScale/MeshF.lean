/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.GridData

@[expose] public section

/-!
# Rational spectral certificates for panels 31 through 36
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

variable {n : ℕ}

namespace NumericBush

/-- Strict signs and interpolation margins on panels 31 through 33. -/
theorem span31 :
    chain ⟨33608089600,1848738009870,1856486777582,513⟩ ⟨33575403520,1852254861965,1859995123297,513⟩
      [⟨⟨33583575040,1851378201290,1859119771556,513⟩,1851816743231,598⟩,
       ⟨⟨33591746560,1850499844079,1858243263899,513⟩,1850939235231,598⟩,
       ⟨⟨33608089600,1848738009870,1856486777582,513⟩,1849619782795,599⟩] = true := by
  decide +kernel

/-- Strict signs and interpolation margins on panels 34 through 36. -/
theorem span34 :
    chain ⟨33673461760,1841621304307,1849414399064,515⟩ ⟨33608089600,1848738009870,1856486777582,513⟩
      [⟨⟨33624432640,1846969298985,1854725657115,513⟩,1847854517791,599⟩,
       ⟨⟨33640775680,1845193651133,1852959894021,515⟩,1846082345950,599⟩,
       ⟨⟨33673461760,1841621304307,1849414399064,515⟩,1843411006200,599⟩] = true := by
  decide +kernel

end NumericBush

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
