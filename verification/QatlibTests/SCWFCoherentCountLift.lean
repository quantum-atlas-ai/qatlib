/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SCWFPrep24.Estimation.Confidence.CoherentInput
public import Qatlib.Concepts.SpinorSampling.NativeRecords.CountCohorts

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Classical BigOperators Matrix
namespace QatlibTests.SCWFCoherentCountLift
open Qatlib.Concepts.SpinorSampling.NativeRecords.SharedCopyPhases
open Qatlib.Concepts.SpinorSampling.NativeRecords.CoherentCountLift
open Qatlib.Concepts.SpinorSampling.NativeRecords.CountCohorts
open Qatlib.Concepts.SpinorSampling.Model.ConfidenceWeakSpin
open Qatlib.Papers.SCWFPrep24.Estimation.Confidence
open Qatlib.Papers.SCWFPrep24.Estimation.Confidence.CoherentInput

/-- The coherent lift is isometric on the entire spin space, not just its selected input tensor. -/
theorem complete_register_isometry {A : Type*} [Fintype A] [DecidableEq A] {Q : ℕ}
    (y : Fin Q → A) : (fullOrbitMatrix y).conjTranspose*fullOrbitMatrix y=1 :=
  fullOrbitMatrix_isometry y

/-- The same known matrix transports every unknown site-spin amplitude in the original full copy basis. -/
theorem unknown_tensor_transport {A : Type*} [Fintype A] [DecidableEq A] {Q : ℕ}
    (y : Fin Q → A) (u : A → Bool → ℂ) (z : Fin Q → A × Bool) :
    (fullOrbitMatrix y*ᵥ(fun t => copyAmplitude u Q (fun j => (y j,t j)))) z=
      if (∀ a,multiplicity (fun j => (z j).1) a=multiplicity y a) then
        Qatlib.Concepts.SpinorSampling.NativeRecords.LabelPhase.orbitCoefficient
          (I := CountFiber y)*copyAmplitude u Q z else 0 := fullOrbitMatrix_apply y u z

/-- The literal original supplied-state density, including its normalization, is reproduced at every complete matrix entry. -/
theorem original_physical_density {A : Type*} [Fintype A] [DecidableEq A] (Q : ℕ)
    (ψ : A → Bool → ℂ) (z w : Fin Q → A × Bool) :
    phaseMean Q (fun ω => originalSuppliedCopies ψ Q ω z*star (originalSuppliedCopies ψ Q ω w))=
      ∑ y : Fin Q → A,(1/(Fintype.card A : ℂ)^Q)*
        (fullOrbitMatrix y*ᵥ(fun t => copyAmplitude ψ Q (fun j => (y j,t j)))) z*
        star ((fullOrbitMatrix y*ᵥ(fun t => copyAmplitude ψ Q (fun j => (y j,t j)))) w) :=
  original_input_count_lift_entry Q ψ z w

/-- The original fixed-sign conditional mixture has the genuine count-indexed pair density entries under a complete basis equivalence. -/
theorem original_conditional_pair_product {E : Type*} [Fintype E] [DecidableEq E] {Q : ℕ}
    (b : ℝ) (y : Fin Q → E × Bool) (ρ : ℝ) (s t : Fin Q → Bool) :
    conditionalDensity b y ρ s t=
      ∏ e : E,physicalPairMixture b (multiplicity y (e,false)) (multiplicity y (e,true)) ρ
        (pairBasisEquiv _ _ (groupPairs y s e)) (pairBasisEquiv _ _ (groupPairs y t e)) :=
  conditionalDensity_entry b y ρ s t

end QatlibTests.SCWFCoherentCountLift
