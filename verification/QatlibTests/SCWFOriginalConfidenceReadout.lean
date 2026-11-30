/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SCWFPrep24.Estimation.Confidence.OriginalLower

@[expose] public section

set_option autoImplicit false
open Qatlib.Foundations.PureStateMath.Reflection
set_option warningAsError true
noncomputable section
open scoped Classical BigOperators Matrix ComplexOrder
namespace QatlibTests.SCWFOriginalConfidenceReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.MixedFidelity.FidelityMetric
open Qatlib.Concepts.MixedFidelity.FidelityMetric.EventReadout
open Qatlib.Papers.SCWFPrep24.Estimation.Confidence
open Qatlib.Papers.SCWFPrep24.Estimation.Confidence.OriginalPhysical
open Qatlib.Papers.SCWFPrep24.Estimation.Confidence.OriginalReadout
open Qatlib.Papers.SCWFPrep24.Estimation.Confidence.DenseTesting

/-- Literal full-domain original physical accuracy, arbitrary real output and common quantum processing imply the full all-confidence copy lower rate, including every natural candidate budget. -/
theorem unrestricted_real_output_lower (d N : ℕ) [NeZero N] (hN : 256≤N) (h4 : 4∣N)
    (hd : d+1=2 ∨ d+1=3) (δ : ℝ) (hδ : 0<δ) (hmax : δ≤1/10)
    (Q K : ℕ) (T : QuantumChannel (InputDim d N Q) K) (P : EventPOVM K ℝ)
    (hacc : AllOriginalAccurate d N h4 Q K T P δ) :
    (N : ℝ)^2*Real.log (1/δ)+(N : ℝ)*Real.sqrt ((N^(d+1) : ℕ)*Real.log (1/δ))≤131072*(Q : ℝ) :=
  original_all_confidence_lower d N hN h4 hd δ hδ hmax Q K T P hacc

/-- A genuine sigma-additive positive operator-valued measure with arbitrary real outcomes is admitted directly, without discretizing its output or measuring addresses first. -/
theorem countably_additive_real_output_lower (d N : ℕ) [NeZero N] (hN : 256≤N) (h4 : 4∣N)
    (hd : d+1=2 ∨ d+1=3) (δ : ℝ) (hδ : 0<δ) (hmax : δ≤1/10)
    (Q K : ℕ) (T : QuantumChannel (InputDim d N Q) K) (P : CountablePOVM K ℝ)
    (hacc : AllOriginalAccurate d N h4 Q K T P.toEvent δ) :
    (N : ℝ)^2*Real.log (1/δ)+(N : ℝ)*Real.sqrt ((N^(d+1) : ℕ)*Real.log (1/δ))≤131072*(Q : ℝ) :=
  original_all_confidence_lower d N hN h4 hd δ hδ hmax Q K T P.toEvent hacc

/-- The same literal complete original quantum inputs used by the estimation family give the exact dense fidelity, with source excitation and legal normalization proved internally. -/
theorem same_full_input_dense_fidelity (d N : ℕ) [NeZero N] (hN : 256≤N) (h4 : 4∣N) (Q : ℕ) :
    (Froot (outerProduct (encodedOriginalInput d N h4 (128/((N : ℝ)^2)) Q (denseLabel d N Q 3)))
      (outerProduct (encodedOriginalInput d N h4 (128/((N : ℝ)^2)) Q (denseLabel d N Q 1))))^2=
        (1-128/((N : ℝ)^2))^(2*Q) := by
  have hb := original_weak_excitation N hN
  exact actual_dense_fidelity d N h4 _ hb.1 (by linarith [hb.2]) Q

end QatlibTests.SCWFOriginalConfidenceReadout
