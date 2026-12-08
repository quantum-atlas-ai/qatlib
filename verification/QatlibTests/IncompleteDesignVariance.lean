/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ImprovedMoM24.MainResults.IncompleteVariance

/-! Ordinary consumers of the shared-record variance for incomplete designs. -/

public section

namespace QatlibTests.IncompleteDesignVariance

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.ImprovedMoM24.MainResults.IncompleteVariance

set_option autoImplicit false

/-- An ordinary module consumes the certificate at the closed source target. -/
theorem use_incomplete_variance : IncompleteVarianceSpec :=
  proves_incomplete_variance

/-- Two uniform draws of pairs from one three-record sample preserve the full-design variance
with weight one half. -/
theorem two_draws_of_pairs {X : Type} [Fintype X] [DecidableEq X]
    (ν : FinDist X) (ψ : (Fin 2 → X) → ℝ) :
    (settingShots (independentSampleLaw (fun _ : Fin 3 => ν))
        (fun _ => uniformSubset (by decide : 2 ≤ 3)) 2).variance (groupAverage (subsetScore ψ)) =
      (independentSampleLaw (fun _ : Fin 2 => ν)).variance ψ / 2 +
        (1 - 1 / (2 : ℝ)) *
          (independentSampleLaw (fun _ : Fin 3 => ν)).variance (completeU ψ) := by
  simpa only [Nat.cast_ofNat] using
    use_incomplete_variance X 3 2 2 ν (by decide) (by decide) ψ

end QatlibTests.IncompleteDesignVariance
