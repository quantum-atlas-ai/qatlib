/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.AmplitudeCountingConsumers
public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.Theorem17Auxiliary

@[expose] public section

/-!
# Exact counting specification

`Theorem17Spec.expected` packages the success and expected-cost claims for the adaptive exact
counter of [BrassardEtAl2002]. For valid estimation grids, it requires success probability at
least 2/3 and a cost bound proportional to `sqrt ((t + 1) * (N - t + 1))`.

## Main statements

* `Theorem17Spec.expected`: the exact-counting success and cost specification.

## References

* [Brassard et al., 2002][BrassardEtAl2002]
-/

set_option backward.isDefEq.respectTransparency false

namespace Qatlib.Concepts.AEMeanReadout.LocalAEBackend.BHMTTh17

end Qatlib.Concepts.AEMeanReadout.LocalAEBackend.BHMTTh17

namespace Qatlib.Concepts.AEMeanReadout.LocalAEBackend.Theorem17Spec
/-- Specifies success probability at least `2/3` and expected cost at most `1000 * sqrt ((S.card
+ 1) * (N - S.card + 1))` for the adaptive exact counter with valid grids. -/
def expected : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (S : Finset (Fin N))
    (hM₀ : 2 ≤ BHMTTh17.exactCountM₀ N)
    (hM : ∀ z₁ z₂ : Fin (BHMTTh17.exactCountM₀ N),
      2 ≤ BHMTTh17.exactCountGrid N
        ((N : ℝ)*Qatlib.Concepts.AmplitudeCore.PreparedReadout.aeEstimate (BHMTTh17.exactCountM₀ N) z₁)
        ((N : ℝ)*Qatlib.Concepts.AmplitudeCore.PreparedReadout.aeEstimate (BHMTTh17.exactCountM₀ N) z₂)),
    BHMTTh17.exactCountSuccessMass hN S hM₀ hM ≥ 2/3 ∧
    BHMTTh17.exactCountCostMass hN S hM₀ hM ≤
      1000*Real.sqrt (((S.card : ℝ)+1)*((N : ℝ)-(S.card : ℝ)+1))
end Qatlib.Concepts.AEMeanReadout.LocalAEBackend.Theorem17Spec
