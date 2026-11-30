/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SCWFPrep24.Estimation.Confidence.PairedPrior
public import Qatlib.Papers.SCWFPrep24.Estimation.Confidence.FullLossNuisance

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Classical BigOperators Matrix
namespace QatlibTests.SCWFFullInputFidelity
open Qatlib.Concepts.MixedFidelity.FidelityMetric
open Qatlib.Concepts.SpinorSampling.Matching.CopyMultiplicities
open Qatlib.Concepts.SpinorSampling.Model
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Qatlib.Papers.SCWFPrep24.Estimation.Confidence
open Qatlib.Papers.SCWFPrep24.Estimation.Confidence.CoherentInput

/-- Every original copy budget has the exact full quantum-input squared-fidelity lower bound, with the same source constants and genuine priors. -/
theorem original_complete_input_fidelity {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    (N Q : ℕ) (hN : 256≤ N) :
    Real.exp (-(216/7 : ℝ)*(128/((N : ℝ)^2))*
      min (Q : ℝ) ((Q : ℝ)*((Q : ℝ)-1)/(Fintype.card (E × Bool) : ℝ)))≤
    (Froot (encodedPhysicalPrior (E := E) (128/((N : ℝ)^2)) (3/4) Q)
      (encodedPhysicalPrior (E := E) (128/((N : ℝ)^2)) (-3/4) Q))^2 :=
  original_weak_full_fidelity N Q hN

/-- The complete unknown physical priors have actual purification Gram matrices and exactly the true address-averaged overlap. -/
theorem original_full_prior_amplitudes {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    (N Q : ℕ) (hN : 256≤ N) :
    ∃ A B : Matrix (Fin Q → (E × Bool) × Bool)
      ((Fin Q → E × Bool) × (E → Fin (Fintype.card (Fin Q → Bool)))) ℂ,
      A*A.conjTranspose=physicalPrior (128/((N : ℝ)^2)) (3/4) Q ∧
      B*B.conjTranspose=physicalPrior (128/((N : ℝ)^2)) (-3/4) Q ∧
      (A.conjTranspose*B).trace=
        ((uniformCopyLaw (E × Bool) Q).expect (actualPairProduct N) : ℂ) :=
  exists_actual_whole_amplitudes N Q hN

/-- The original complete loss pays its phase-sensitive velocity nuisance for every pointwise unit spinor, without an extra global Bloch restriction. -/
theorem original_velocity_nuisance {S : Type} [Fintype S] [Nonempty S] [DecidableEq S]
    {d : ℕ} (a b c k : S → ℝ) (hz : ∀ x,a x^2+b x^2+c x^2+k x^2=1)
    (e : Fin d → Equiv.Perm S) (h lam : ℝ) (hh : h≠0) :
    0≤ spinorDiscreteLoss a b c k (fun _ _ => 0) e h 1 lam-
      (2*lam^2/h^2)*(∑ j : Fin d,bellMean a b c k ((e j).trans (e j))) ∧
    spinorDiscreteLoss a b c k (fun _ _ => 0) e h 1 lam-
      (2*lam^2/h^2)*(∑ j : Fin d,bellMean a b c k ((e j).trans (e j)))≤(d : ℝ)/h^2 :=
  original_full_loss_velocity_nuisance a b c k hz e h lam hh

end QatlibTests.SCWFFullInputFidelity
