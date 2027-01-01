/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.GridData

@[expose] public section

/-!
# Rational spectral certificates for panels 7 through 12
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

variable {n : ℕ}

namespace NumericBush

/-- Strict signs and interpolation margins on panels 7 through 9. -/
theorem span7 :
    chain ⟨25150095360,2232280003658,2262549119127,423⟩ ⟨18862571520,2044102766408,2089004393215,385⟩
      [⟨⟨20958412800,2142367260266,2182550221178,397⟩,2097343290948,503⟩,
       ⟨⟨23054254080,2206227894168,2241544219174,409⟩,2178797746091,515⟩,
       ⟨⟨25150095360,2232280003658,2262549119127,423⟩,2224216098575,527⟩] = true := by
  decide +kernel

/-- Strict signs and interpolation margins on panels 10 through 12. -/
theorem span10 :
    chain ⟨28293857280,2191315095539,2213560027391,445⟩ ⟨25150095360,2232280003658,2262549119127,423⟩
      [⟨⟨26198016000,2229888920827,2257552620862,431⟩,2232426641031,535⟩,
       ⟨⟨27245936640,2216454009420,2241446932863,437⟩,2224591347884,543⟩,
       ⟨⟨28293857280,2191315095539,2213560027391,445⟩,2205392059441,549⟩] = true := by
  decide +kernel

end NumericBush

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
