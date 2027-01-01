/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.GridData

@[expose] public section

/-!
# Rational spectral certificates for panels 49 through 54
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

variable {n : ℕ}

namespace NumericBush

/-- Strict signs and interpolation margins on panels 49 through 51. -/
theorem span49 :
    chain ⟨40897085440,344447152867,385836606360,599⟩ ⟨37759221760,1148140920509,1176573577412,591⟩
      [⟨⟨38805176320,901967955013,934537068820,595⟩,1027995768397,601⟩,
       ⟨⟨39851130880,633487585745,670117290736,599⟩,770373599585,601⟩,
       ⟨⟨40897085440,344447152867,385836606360,599⟩,491511933226,601⟩] = true := by
  decide +kernel

/-- Strict signs and interpolation margins on panels 52 through 54. -/
theorem span52 :
    chain ⟨41943040000,-4,83886079996,600⟩ ⟨40897085440,344447152867,385836606360,599⟩
      [⟨⟨41420062720,191218079556,236944656772,599⟩,268805543485,601⟩,
       ⟨⟨41681551360,109395082552,160921442600,599⟩,151193053512,601⟩,
       ⟨⟨41943040000,-4,83886079996,600⟩,62892025093,601⟩] = true := by
  decide +kernel

end NumericBush

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
