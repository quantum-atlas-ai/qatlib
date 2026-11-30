/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.NonHermitian.WaveModels.FeedbackWaveModes

open Matrix
open Qatlib.Foundations.PureStateMath (QState)
open Qatlib.Concepts.NonHermitian.WaveModels

-- Nonpositive net work gives a nonpositive imaginary eigenfrequency.
example {I : Type*} [Fintype I] [DecidableEq I] {K D F : Matrix I I ℂ} (hK : K.IsHermitian)
    {u v : QState I} {ω : ℂ}
    (he : effectiveGenerator K D F *ᵥ Sum.elim u v = ω • Sum.elim u v)
    (hEnergy : 0 < waveEnergy K u v) (hWork : velocityWork D F v ≤ 0) : ω.im ≤ 0 := by
  simpa using (effective_mode_spectral_bounds hK he hEnergy (le_refl (velocityWork D F v)) hWork).2
