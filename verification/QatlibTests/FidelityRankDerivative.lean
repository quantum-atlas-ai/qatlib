/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.FidSuscQFI14.MainResults.DensityDerivative

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.FidSuscQFI14.MainResults
open scoped ComplexOrder

example {θ : ℝ} (hl : -(1 / 2 : ℝ) < θ) (hr : θ < 1 / 2) :
    (varyingDensity θ).PosSemidef ∧ (varyingDensity θ).trace = 1 ∧
      (varyingDensity θ).rank = 2 :=
  varying_density_physical hl hr

example (overlap : QutritMatrix) :
    deriv (fun θ => varyingDensity θ 0 0) 0 ≠
      printedDerivativeEntry (varyingWeights 0) ![1, -1, 0] overlap 0 0 :=
  (printed_derivative_counterexample overlap).2

example :
    (∀ i, rotatingDensity 0 i 2 = 0) ∧
      deriv (fun θ => rotatingDensity θ 0 2) 0 = (1 / 2 : ℂ) :=
  ⟨rotating_derivative_crosses_support.1, rotating_derivative_crosses_support.2.2⟩

open scoped MatrixOrder Matrix.Norms.L2Operator

example (B : QutritMatrix) (j : Fin 3) :
    (CFC.sqrt (rotatingDensity 0) * B * CFC.sqrt (rotatingDensity 0)) 2 j = 0 :=
  sqrt_sandwich_supported B 2 j (Or.inl rfl)

example (L : QutritMatrix)
    (hL : rotatingTangent =
      (1 / 2 : ℂ) • (rotatingDensity 0 * L + L * rotatingDensity 0)) :
    L 0 2 = 2 :=
  rotating_sld_support_entry L hL

example : ∃ L : QutritMatrix, L.IsHermitian ∧
    rotatingTangent = (1 / 2 : ℂ) • (rotatingDensity 0 * L + L * rotatingDensity 0) :=
  rotating_sld_exists
