/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SCWFPrep24.Estimation.NullRisk.PaidBell

@[expose] public section


open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Classical BigOperators
namespace QatlibTests.SCWFNullComparatorBorn
open Qatlib.Concepts.SpinorSampling.Retained.PhysicalBell
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpinorSampling.Model
open Qatlib.Concepts.SpinorSampling.Retained.NativeCapture
open Qatlib.Papers.SCWFPrep24.Estimation.NullRisk

/-- Every actual joint address/outcome probability is the literal Born weight after the same two sequential three-CX captures and conditional Bell word; misses are retained. -/
theorem complete_two_capture_Born {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (ψ : S → Bool → ℂ) (hψ : ∀ x,
      Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin.qubitMass (ψ x)=1)
    (τ : S → S) (z : S × S × Reg 2) :
    (pairedBellLaw ψ hψ τ).prob z = BornProb
      (Run (1 : Matrix (Reg 2) (Reg 2) ℂ)
        (postCaptureProgram (decide (z.2.1=τ z.1)))
        (twoCapturedSpins (suppliedSpinAt ψ z.1) (suppliedSpinAt ψ z.2.1))) z.2.2 :=
  pairedBellLaw_actual_Born ψ hψ τ z

/-- The actual same Bell return has exact unconditional first and second moments over the complete supplied address law, for the real public raw coefficient. -/
theorem complete_two_capture_raw_moments {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (ψ : S → Bool → ℂ) (hψ : ∀ x,
      Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin.qubitMass (ψ x)=1)
    (τ : S → S) (lam : ℝ) :
    (pairedBellLaw ψ hψ τ).expect (pairedBellScore τ (16*(Fintype.card S : ℝ)*lam^2)) =
      (16*(Fintype.card S : ℝ)*lam^2)*
        (∑ x, Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin.bellProbability
          (ψ x) (ψ (τ x)))/(Fintype.card S : ℝ)^2 ∧
    (pairedBellLaw ψ hψ τ).expect
      (fun z => (pairedBellScore τ (16*(Fintype.card S : ℝ)*lam^2) z)^2) =
      (16*(Fintype.card S : ℝ)*lam^2)^2*
        (∑ x, Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin.bellProbability
          (ψ x) (ψ (τ x)))/(Fintype.card S : ℝ)^2 :=
  ⟨pairedBellScore_mean ψ hψ τ _,pairedBellScore_second ψ hψ τ _⟩

/-- Every branch pays six actual capture CX gates, while the conditional Bell test's expected cost alone is 2/M. -/
theorem complete_two_capture_gate_costs {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (ψ : S → Bool → ℂ) (hψ : ∀ x,
      Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin.qubitMass (ψ x)=1)
    (τ : S → S) :
    GateCount (captureSwapProgram 3 0 1)+GateCount (captureSwapProgram 3 0 2)=6 ∧
    (pairedBellLaw ψ hψ τ).expect (fun z =>
      (GateCount (postCaptureProgram (decide (z.2.1=τ z.1))) : ℝ)) =
        2/(Fintype.card S : ℝ) :=
  ⟨two_captures_paid.1,pairedBell_expected_test_gates ψ hψ τ⟩

end QatlibTests.SCWFNullComparatorBorn
