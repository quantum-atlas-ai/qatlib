/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GateNoiseShad23.MainResults.LocalPauliVariance

/-! Ordinary consumers of the measured Pauli variance under gate-dependent right noise. -/

public section

namespace QatlibTests.GateNoisePauliVariance

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Papers.GateNoiseShad23.MainResults.LocalPauliVariance

set_option autoImplicit false

/-- A regular module uses the certificate at the closed source target. -/
theorem use_local_pauli_variance : LocalPauliVarianceSpec :=
  proves_local_pauli_variance

/-- For one qubit and two distinct retained gate labels, the target applies to separately
specified axis-dependent noise maps for the two labels. -/
theorem two_label_variance
    (labels : (Fin 1 → Fin 3) → FinDist Bool)
    (first second : (Fin 1 → Fin 3) → QuantumChannel 2 2)
    (ρ : Operator 2) (hρ : IsDensityOperator ρ) (p : Fin 3) :
    (noisyRecord 1 labels (fun a g => if g then first a else second a) ρ hρ).variance
      (wordScore (fun _ : Fin 1 => some p)) ≤ 3 := by
  simpa [tensorPauliWeight] using
    (use_local_pauli_variance Bool 1 labels
      (fun a g => if g then first a else second a) ρ hρ (fun _ => some p)).2

end QatlibTests.GateNoisePauliVariance
