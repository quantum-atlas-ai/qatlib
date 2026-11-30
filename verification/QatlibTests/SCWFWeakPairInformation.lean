/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SCWFPrep24.Estimation.Confidence.WeakPair

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Classical BigOperators ComplexOrder
namespace QatlibTests.SCWFWeakPairInformation
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.MixedFidelity.FidelityMetric
open Qatlib.Concepts.MixedFidelity.FidelityMetric.FinitePreparation
open Qatlib.Concepts.MixedFidelity.FidelityMetric.PairPurification
open Qatlib.Concepts.SpinorSampling.Model.ConfidenceWeakSpin

/-- The actual preparation channel sends every diagonal input to its literal fixed pure-state mixture. -/
theorem literal_preparation_output {D E : ℕ} (ψ : Fin D → QState (Fin E))
    (hψ : ∀ i,Normalized (ψ i)) (p : Fin D → ℝ) :
    (preparationChannel ψ hψ).map (diagDensity p)=
      ∑ i,(p i : ℂ) • outerProduct (ψ i) :=
  preparationChannel_diagonal ψ hψ p

/-- The actual padded four-column witness is normalized and has exactly the original sign-law partial trace. -/
theorem literal_normalized_purification {D : ℕ} (u v : Fin 2 → QState (Fin D))
    (hn : ∀ i,Normalized (sourceStates u v i)) (ρ : ℝ) (hlo : -1 ≤ ρ) (hhi : ρ ≤ 1) :
    Normalized (paddedWitness u v ρ) ∧
      PartialTrace (outerProduct (paddedWitness u v ρ))=
        ∑ i,(signPairLaw ρ i : ℂ) • outerProduct (sourceStates u v i) :=
  paddedWitness_isPurification u v hn ρ hlo hhi

/-- The actual weak-spin conditional states satisfy the source's complete pair-information inequality, including zero and unequal copy counts. -/
theorem complete_original_conditional_information (b : ℝ) (r s : ℕ) (a ρ ξ : ℝ)
    (hb0 : 0 ≤ b) (hbhalf : b ≤ 1/2) (ha : a<1) (hρ : |ρ| ≤ a) (hξ : |ξ| ≤ a) :
    1-Froot (physicalPairMixture b r s ρ) (physicalPairMixture b r s ξ) ≤
      (3/(2*(1-a^2)))*b*(min r s : ℕ)*(ρ-ξ)^2 :=
  physical_pair_original_information b r s a ρ ξ hb0 hbhalf ha hρ hξ

/-- The literal original fixed weak excitation and correlations require no supplied fidelity or loss-gap certificate. -/
theorem original_public_parameter_information (N r s : ℕ) (hN : 256 ≤ N) :
    1-Froot (physicalPairMixture (128/((N : ℝ)^2)) r s (3/4))
      (physicalPairMixture (128/((N : ℝ)^2)) r s (-3/4)) ≤
        (54/7 : ℝ)*(128/((N : ℝ)^2))*(min r s : ℕ) :=
  Qatlib.Papers.SCWFPrep24.Estimation.Confidence.original_conditional_pair_information N r s hN

/-- The same actual quantum states have the positive fidelity floor used by the exponential-confidence step. -/
theorem original_positive_fidelity_floor (N r s : ℕ) (hN : 256 ≤ N) :
    (1/4 : ℝ) ≤ Froot (physicalPairMixture (128/((N : ℝ)^2)) r s (3/4))
      (physicalPairMixture (128/((N : ℝ)^2)) r s (-3/4)) :=
  Qatlib.Papers.SCWFPrep24.Estimation.Confidence.original_conditional_pair_floor N r s hN

/-- With either supplied cohort absent, the genuine original quantum states have root fidelity exactly one. -/
theorem original_zero_count_fidelity (N r s : ℕ) (hN : 256 ≤ N) (hz : r=0 ∨ s=0) :
    Froot (physicalPairMixture (128/((N : ℝ)^2)) r s (3/4))
      (physicalPairMixture (128/((N : ℝ)^2)) r s (-3/4))=1 :=
  Qatlib.Papers.SCWFPrep24.Estimation.Confidence.original_conditional_pair_zero_count N r s hN hz

end QatlibTests.SCWFWeakPairInformation
