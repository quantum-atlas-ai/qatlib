/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SCWFPrep24.Estimation.Confidence.OriginalOperational

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Classical BigOperators Matrix ComplexOrder
namespace QatlibTests.SCWFOriginalOperationalRate
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MixedFidelity.FidelityMetric
open Qatlib.Concepts.MixedFidelity.FidelityMetric.CopyBudgetPadding
open Qatlib.Papers.SCWFPrep24.Estimation.Confidence.OriginalReadout

/-- The original full-domain failure guarantee is consumed on actual unpadded stopping branch probabilities, and the conclusion retains the full confidence rate and every natural maximum budget. -/
theorem maximum_budget_original_lower (d N : ℕ) [NeZero N] (hN : 256≤N) (h4 : 4∣N)
    (hd : d+1=2 ∨ d+1=3) (δ : ℝ) (hδ : 0<δ) (hmax : δ≤1/10) (Q : ℕ)
    (P : OrdinaryCopyStopping ((Fin (d+1) → Fin N) × Bool) ℝ Q)
    (hacc : OperationalAccurate d N Q P δ) :
    (N : ℝ)^2*Real.log (1/δ)+(N : ℝ)*Real.sqrt ((N^(d+1) : ℕ)*Real.log (1/δ))≤131072*(Q : ℝ) :=
  original_operational_all_confidence_lower d N hN h4 hd δ hδ hmax Q P hacc

/-- Physical operation laws derive the same complete-register event readout for every normalized unknown input, without finite outcomes, finite histories or an assumed padded representation. -/
theorem complete_input_same_operational_event {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]
    {Q D : ℕ} (P : OrdinaryCopyStopping I Ω Q) (e : Fin D ≃ Copies I Q)
    (v : I → ℂ) (hv : ∑ i,v i*star (v i)=1) (s : Set Ω) :
    (P.toCausal.toReadout e).born (outerProduct (CopyBudgetPadding.encodedCopies e v)) s=
      (P.runProbability v s Q).re := P.readout_probability e v hv s

end QatlibTests.SCWFOriginalOperationalRate
