/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SCWFPrep24.Estimation.Confidence.PairInformation
public import Qatlib.Papers.SCWFPrep24.Estimation.Confidence.WeakPromise
public import Qatlib.Concepts.MixedFidelity.FidelityMetric.IsometricMixture

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Classical BigOperators Matrix
namespace QatlibTests.SCWFConfidenceFactors
open Qatlib.Concepts.SpinorSampling.NativeRecords.SharedCopyPhases
open Qatlib.Concepts.SpinorSampling.Matching.CopyMultiplicities
open Qatlib.Concepts.SpinorSampling.Model.ConfidenceWeakSpin
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Qatlib.Papers.SCWFPrep24.Estimation.Confidence
open Qatlib.Papers.SCWFPrep24.Estimation.NullRisk
open Qatlib.Concepts.MixedFidelity.FidelityMetric.IsometricMixture

/-- The actual address law, rather than a supplied moment bound, controls the average genuine pair-fidelity product. -/
theorem true_address_Jensen {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    (N Q : ℕ) (hN : 256≤N) :
    Real.exp (-(216/7 : ℝ)*(128/((N : ℝ)^2))*
      (uniformCopyLaw (E × Bool) Q).expect (fun y => (pairedMinCount y : ℝ)))≤
        (uniformCopyLaw (E × Bool) Q).expect (actualPairProduct N) :=
  actualPairProduct_expect_exp N Q hN

/-- Every original weak fixed-sign and shared-phase field obeys the public Bell bound on each address map. -/
theorem all_hidden_inputs_public_Bell {A : Type} [Fintype A] [Nonempty A]
    (N Q : ℕ) (hN : 256≤N) (σ : A → ℝ) (hσ : ∀ a,(σ a)^2=1)
    (ω : A → Fin (Q+1)) (τ : A → A) :
    bellMean (real0 (sharedPhaseField (fun a => weakSpin (128/((N : ℝ)^2)) (σ a)) Q ω))
      (imag0 (sharedPhaseField (fun a => weakSpin (128/((N : ℝ)^2)) (σ a)) Q ω))
      (real1 (sharedPhaseField (fun a => weakSpin (128/((N : ℝ)^2)) (σ a)) Q ω))
      (imag1 (sharedPhaseField (fun a => weakSpin (128/((N : ℝ)^2)) (σ a)) Q ω)) τ≤256/((N : ℝ)^2) :=
  original_weak_phase_bell_bound N Q hN σ hσ ω τ

/-- The actual environment-tagged mixture amplitudes have exactly the required reduced matrix. -/
theorem actual_environment_gram {Y R S E : Type*} [Fintype Y] [Fintype S] [Fintype E]
    (p : Y → ℝ) (hp : ∀ y,0≤p y) (K : Y → Matrix R S ℂ) (X : Y → Matrix S E ℂ) :
    amplitude p K X*(amplitude p K X).conjTranspose=
      ∑ y : Y,(p y : ℂ) • (K y*(X y*(X y).conjTranspose)*(K y).conjTranspose) :=
  amplitude_gram p hp K X

/-- The full purification overlap uses the same known isometries and actual weights. -/
theorem actual_environment_overlap {Y R S E : Type*}
    [Fintype Y] [Fintype R] [Fintype S] [Fintype E] [DecidableEq S]
    (p : Y → ℝ) (hp : ∀ y,0≤p y) (K : Y → Matrix R S ℂ)
    (hK : ∀ y,(K y).conjTranspose*K y=1) (X Z : Y → Matrix S E ℂ) :
    ((amplitude p K X).conjTranspose*amplitude p K Z).trace=
      ∑ y : Y,(p y : ℂ)*((X y).conjTranspose*Z y).trace := amplitude_overlap p hp K hK X Z

end QatlibTests.SCWFConfidenceFactors
