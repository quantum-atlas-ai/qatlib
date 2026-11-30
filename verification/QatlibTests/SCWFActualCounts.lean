/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SCWFPrep24.Estimation.Confidence.AddressCounts
public import Qatlib.Concepts.SpinorSampling.NativeRecords.KnownCountPermutation
public import Qatlib.Foundations.FiniteStats.BornEstimator.ConfidenceLog

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Classical BigOperators Matrix
namespace QatlibTests.SCWFActualCounts
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Qatlib.Papers.SCWFPrep24.Estimation.Confidence
open Qatlib.Papers.SCWFPrep24.Estimation.Confidence.AddressCounts
open Qatlib.Concepts.SpinorSampling.NativeRecords.SharedCopyPhases
open Qatlib.Concepts.SpinorSampling.NativeRecords.KnownCountPermutation
open Qatlib.Concepts.SpinorSampling.Matching.CopyMultiplicities

/-- The same actual iid address law has the exact distinct-address count cross moment. -/
theorem actual_count_moment {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    (Q : ℕ) (a b : A) (hab : a≠b) :
    (uniformCopyLaw A Q).expect (fun x => (multiplicity x a : ℝ)*(multiplicity x b : ℝ))=
      (Q : ℝ)*((Q : ℝ)-1)/(Fintype.card A : ℝ)^2 := actual_count_cross_moment Q a b hab

/-- Both collision scales follow from the actual physical-address product law, with zero and one copy retained. -/
theorem actual_paired_count_bound {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    (Q : ℕ) : (uniformCopyLaw (E × Bool) Q).expect (fun x => (pairedMinCount x : ℝ)) ≤
      min ((Q : ℝ)/2) ((Q : ℝ)*((Q : ℝ)-1)/(2*(Fintype.card (E × Bool) : ℝ))) :=
  actual_paired_count_expect Q

/-- The original entire physical input actually realizes the address law used for the count moments. -/
theorem original_physical_address_law {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    (ψ : A → Bool → ℂ) (hψ : ∀ a,qubitMass (ψ a)=1)
    (Q : ℕ) (ω : A → Fin (Q+1)) (x : Fin Q → A) :
    (∑ s : Fin Q → Bool,Complex.normSq (originalSuppliedCopies ψ Q ω
      (fun j => (x j,s j))))=(uniformCopyLaw A Q).prob x :=
  original_copy_address_probability ψ hψ Q ω x

/-- The known-address permutation is isometric on the entire unknown spin register. -/
theorem whole_spin_register_isometry {A : Type*} [Fintype A] [DecidableEq A] {Q : ℕ}
    (x y : Fin Q → A) (h : ∀ a,multiplicity x a=multiplicity y a) :
    ((spinPermutation x y h).permMatrix ℂ).conjTranspose*(spinPermutation x y h).permMatrix ℂ=1 :=
  spinPermutation_isometry x y h

/-- One hypothesis-independent matrix transports every actual unknown site-spin tensor, with the correct permutation orientation. -/
theorem original_unknown_spin_transport {A : Type*} [Fintype A] [DecidableEq A] {Q : ℕ}
    (x y : Fin Q → A) (h : ∀ a,multiplicity x a=multiplicity y a)
    (u : A → Bool → ℂ) (s : Fin Q → Bool) :
    (((spinPermutation x y h).permMatrix ℂ)*ᵥ
      (fun t : Fin Q → Bool => copyAmplitude u Q (fun j => (y j,t j)))) s=
        copyAmplitude u Q (fun j => (x j,s j)) := spinPermutation_apply x y h u s

/-- The full original confidence interval has a single valid logarithmic constant. -/
theorem all_original_confidence_values (δ : ℝ) (hδ : 0<δ) (hmax : δ ≤ 1/10) :
    Real.log (1/δ)/16 ≤ Real.log (1/(8*δ)) :=
  Qatlib.Foundations.FiniteStats.BornEstimator.ConfidenceLog.uniform_confidence_log δ hδ hmax

end QatlibTests.SCWFActualCounts
