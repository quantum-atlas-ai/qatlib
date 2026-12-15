/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.AmpTransform.NoiseEnvelope.AmplifiedFourierProbabilities
public import Qatlib.Concepts.Search.Amplitude.AmpTransform.SuccessRatio.AmplifiedPeriodRecovery

@[expose] public section

/-!
# Success ratio and runtime specification

`SuccessRatioAndRuntime` packages the probability ratio for nonzero amplified Fourier outcomes
and the expected counted query budget for verified period recovery. Its two clauses use the
marked progression promise and the additional separation assumptions needed for continued
fraction decoding. See [Cornwell2014] for background.

## Main statements

* `SuccessRatioAndRuntime`: The conjunction of amplified versus baseline nonzero outcome
  probability bounds and an expected query budget for fresh, verified period recovery.

## References

* [Cornwell, 2014][Cornwell2014]
-/

set_option backward.isDefEq.respectTransparency false

open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

open Qatlib.Concepts.AmpTransform.ErrorStream
open Qatlib.Concepts.AmpTransform.NoiseEnvelope

open Qatlib.Foundations.PureStateMath
set_option autoImplicit false
open scoped Classical BigOperators
namespace Qatlib.Concepts.AmpTransform.SuccessRatio

/-- The conjunction of amplified versus baseline nonzero outcome probability bounds and an
expected query budget for fresh, verified period recovery. -/
def SuccessRatioAndRuntime : Prop :=
  (  ∀ (N : ℕ) (hN : 0 < N) (s M P : ℕ) (f : Fin N → Bool),
    2 ≤ M → 0 < P → s + (M - 1) * P < N → 2 * M ≤ N → AQMarkPromise f s M P →
    let S_ALG : Finset (Fin N) := Finset.univ.filter (fun y => y.val ≠ 0)
    MeasureProb (aqState N hN M (aqProgressionSet N s M P)) S_ALG =
      aqRatio N M * MeasureProb (aqPhaseBaseline N hN (aqProgressionSet N s M P)) S_ALG ∧
    (N : ℝ) ^ 2 / (4 * (M : ℝ) * ((N - M : ℕ) : ℝ)) * (1 - 2 * (M : ℝ) / (N : ℝ)) ^ 2 ≤
      aqRatio N M ∧
    aqRatio N M ≤ (N : ℝ) ^ 2 / (4 * (M : ℝ) * ((N - M : ℕ) : ℝ))) ∧
    (∀ (N : ℕ) (hN : 0 < N) (s M P B R : ℕ) (f : Fin N → Bool),
    2 ≤ M → 2 ≤ P → s + (M - 1) * P < N →
    2 * M ≤ N → M * P ≤ N → P ≤ B → 2 * B ^ 2 < N → AQMarkPromise f s M P →
    (∑ ω : Fin R → Fin N, aqFreshMass N hN M s P ω *
      ((aqRetry f s M B (aqRounds N M) (List.ofFn ω)).2 : ℝ)) ≤
        ((aqRounds N M + 3 : ℕ) : ℝ) / aqSuccessLower N M P)

end Qatlib.Concepts.AmpTransform.SuccessRatio
