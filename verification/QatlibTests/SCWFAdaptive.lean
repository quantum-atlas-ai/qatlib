/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddressPathPoincare
public import Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddressBoxGridEnergy
public import Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddressAxisCertificate
public import Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddressTrainedMain
public import Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddressTrainedOriginal
public import Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddressFunctional
public import Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddressCountMap
public import Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddressPilotProjection

@[expose] public section


open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace QatlibTests.SCWFAdaptive

section
open Qatlib.Concepts.SpinorSampling.Adaptive Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress
open Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress.BoxPoincare
open scoped BigOperators

/-- Complete fixed-source statement `SCWFPreliminary.PartialAddress.BoxPoincare.even_path_poincare`; every original binder, hypothesis, and output is retained. -/
theorem complete_PartialAddressPathPoincare_even_path_poincare (f : ℕ → ℝ) (m : ℕ) (hm : 0< m) :
    (∑ i : Fin (2*m),(f i.val-pathMean f (2*m))^2)/((2*m : ℕ) : ℝ) ≤
      (((2*m : ℕ) : ℝ)/4)*pathEnergy f 0 (2*m-1) := by
  exact Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress.BoxPoincare.even_path_poincare f m hm
end

section
open Qatlib.Concepts.SpinorSampling.Adaptive Qatlib.Foundations.ProbabilityCore.Concentration Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress
open Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress.BoxGridEnergy

/-- Complete fixed-source statement `SCWFPreliminary.PartialAddress.BoxGridEnergy.native_average_defect_promise`; every original binder, hypothesis, and output is retained. -/
theorem complete_PartialAddressBoxGridEnergy_native_average_defect_promise (C m d r : ℕ) [NeZero C] [NeZero m]
    [NeZero (2*m)] [NeZero (C*(2*m))]
    (hN : 2^r=C*(2*m)*2) (offset : Fin d → Fin (C*(2*m)))
    (a b c k : (Fin d → Fin (2^r)) → ℝ)
    (hz : ∀ x,a x^2+b x^2+c x^2+k x^2=1)
    (p0 : ℝ) (hp : ∀ j : Fin d,
      RetainedSpin.bellMean a b c k (periodicDoubleShift d (2^r) j) ≤ p0) :
    PilotVector.averageDefect (NativePilot.actualFields
      (GridPatch.nativeGridEquiv C (2*m) d r hN offset) a b c k) ≤
      (d : ℝ)*((2*m : ℕ) : ℝ)^2*p0 := by
  exact Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress.BoxGridEnergy.native_average_defect_promise C m d r hN offset a b c k hz p0 hp
end

section
open Qatlib.Concepts.SpinorSampling.Adaptive Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress
open Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress.AxisCertificate
open scoped BigOperators
open FiniteAxisWord AxisRisk

/-- Complete fixed-source statement `SCWFPreliminary.PartialAddress.AxisCertificate.nonneg_correct`; every original binder, hypothesis, and output is retained. -/
theorem complete_PartialAddressAxisCertificate_nonneg_correct (q : Quad) : nonneg q=true ↔ 0≤evaluate q := by
  exact Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress.AxisCertificate.nonneg_correct q
end

section
open Qatlib.Concepts.SpinorSampling.Adaptive Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress
open Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress.AxisCertificate
open scoped BigOperators
open FiniteAxisWord AxisRisk

/-- Complete fixed-source statement `SCWFPreliminary.PartialAddress.AxisCertificate.check_sound`; every original binder, hypothesis, and output is retained. -/
theorem complete_PartialAddressAxisCertificate_check_sound (s : Fin 3 → ℚ) (τ : ℚ) (gs : List Gate) (hc : check s τ gs=true) :
    accepted (fun i => (s i : ℝ)) (τ : ℝ) gs := by
  exact Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress.AxisCertificate.check_sound s τ gs hc
end

section
open Qatlib.Concepts.SpinorSampling.Adaptive Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress
open Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress.AxisCertificate
open scoped BigOperators
open FiniteAxisWord AxisRisk
variable {B A : Type} [Fintype B] [Fintype A] [Nonempty B] [Nonempty A]
  [DecidableEq B] [DecidableEq A]

omit [Nonempty A] [DecidableEq A] in
/-- Complete fixed-source statement `SCWFPreliminary.PartialAddress.AxisCertificate.checked_good_minority`; every original binder, hypothesis, and output is retained. -/
theorem complete_PartialAddressAxisCertificate_checked_good_minority {n : ℕ} (m : Fin 3 → B × A → ℝ)
    (Ω : Fin 3 → Fin n → (B × A) × Bool) (words : B → List Gate) (τ : ℚ)
    (hr : ∀ b,length (PilotVector.boxVector m b) ≤ 1)
    (hτ0 : 0<τ) (hτ1 : τ ≤ 1/2)
    (hc : ∀ b,check (fun h => PilotProjection.counterMeanQ b (Ω h)) τ (words b)=true)
    (hq : PilotVector.averageDefect m ≤ (τ : ℝ)/32)
    (he : PilotVector.averageError m Ω ≤ (τ : ℝ)/16) :
    PilotVector.averageMinority m (fun b => wordAxis (words b)) ≤ 17*(τ : ℝ)/32 := by
  exact Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress.AxisCertificate.checked_good_minority m Ω words τ hr hτ0 hτ1 hc hq he
end

section
open Qatlib.Concepts.SpinorSampling.Adaptive Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress
open Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress.TrainedMain
open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open RetainedSpin FiniteAxisWord UniformMatching
variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
variable {T : Type} [Fintype T]

/-- Complete fixed-source statement `SCWFPreliminary.PartialAddress.TrainedMain.trained_law_native`; every original binder, hypothesis, and output is retained. -/
theorem complete_PartialAddressTrainedMain_trained_law_native (p : FinDist T) (u v : E → Bool → ℂ)
    (hu : ∀ e,qubitMass (u e)=1) (hv : ∀ e,qubitMass (v e)=1)
    (words : T → E → List Gate) (n : ℕ) (z : T × (Fin n → GlobalRecord E)) :
    (trainedLaw p u v hu hv words n).prob z=
      p.prob z.1*∏ i,wordNativeProb u v (words z.1) (z.2 i) := by
  exact Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress.TrainedMain.trained_law_native p u v hu hv words n z
end

section
open Qatlib.Concepts.SpinorSampling.Adaptive Qatlib.Foundations.ProbabilityCore.Concentration Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress
open Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress.TrainedOriginal
open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open RetainedSpin FiniteAxisWord UniformMatching

/-- Complete fixed-source statement `SCWFPreliminary.PartialAddress.TrainedOriginal.original_matching_tail`; every original binder, hypothesis, and output is retained. -/
theorem complete_PartialAddressTrainedOriginal_original_matching_tail (C m d r : ℕ) [NeZero C] [NeZero m]
    [NeZero (2*m)] [NeZero (C*(2*m))]
    (hN : 2^r=C*(2*m)*2) (offset : Fin d → Fin (C*(2*m))) (axis : Fin d)
    (a b c k : (Fin d → Fin (2^r)) → ℝ)
    (hz : ∀ x,a x^2+b x^2+c x^2+k x^2=1)
    (p0 : ℝ) (hp : ∀ j : Fin d,bellMean a b c k (periodicDoubleShift d (2^r) j)≤p0)
    (α β τ ε : ℚ) (hα : 0<α) (hβ : 0<β) (hτ : 0<τ) (hτ1 : τ≤1/2)
    (hbudget : (d : ℝ)*((2*m : ℕ) : ℝ)^2*p0≤(τ : ℝ)/32)
    (words : PilotRecord C d r α τ → TrainedGrid.Box C d → List Gate)
    (hcheck : ∀ Ω box,AxisCertificate.check
      (fun h => PilotProjection.counterMeanQ box
        (fun i => NativePilot.recordEquiv (GridPatch.nativeGridEquiv C (2*m) d r hN offset) (Ω h i)))
      τ (words Ω box)=true)
    (n : ℕ) (hcount : checkedXYZCountQ (2*Fintype.card (TrainedGrid.Edge C m d axis)) τ ε β=some n) :
    (originalLaw C m d r hN offset axis a b c k hz α τ words n).expect
      (fun z => if (ε : ℝ)< |(CountMap.sparseCountValueQ z.2 : ℝ)-target C m d r hN offset axis a b c k|
        then (1 : ℝ) else 0)≤(α : ℝ)+(β : ℝ) := by
  exact Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress.TrainedOriginal.original_matching_tail C m d r hN offset axis a b c k hz p0 hp α β τ ε hα hβ hτ hτ1 hbudget words hcheck n hcount
end

section
open Qatlib.Concepts.SpinorSampling.Adaptive Qatlib.Foundations.ProbabilityCore.Concentration Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress
open Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress.FunctionalProgram
open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open RetainedSpin FiniteAxisWord UniformMatching

/-- Complete fixed-source statement `SCWFPreliminary.PartialAddress.FunctionalProgram.trained_confidence`; every original binder, hypothesis, and output is retained. -/
theorem complete_PartialAddressFunctional_trained_confidence (C m d r : ℕ) [NeZero C] [NeZero m] [NeZero (2*m)] [NeZero (C*(2*m))]
    (hN : 2^r=C*(2*m)*2) (hd : 0<d) (a b c k : (Fin d → Fin (2^r)) → ℝ)
    (hz : ∀ x,a x^2+b x^2+c x^2+k x^2=1) (p0 : ℚ)
    (hp : ∀ j,bellMean a b c k (periodicDoubleShift d (2^r) j)≤(p0 : ℝ))
    (δ τ ε : ℚ) (hδ : 0<δ) (hτ : 0<τ) (hτ1 : τ≤1/2)
    (hbudget : (d : ℝ)*((2*m : ℕ) : ℝ)^2*(p0 : ℝ)≤(τ : ℝ)/32)
    (n : ℕ) (hcount : checkedXYZCountQ ((2^r)^d) τ (ε/(d : ℚ)) (failureShare d δ)=some n)
    (words : Words C m d r (PilotVector.pilotCountQ ((2*C)^d) (failureShare d δ) τ) n)
    (hcheck : ∀ i h Ω box,AxisCertificate.check (fun axis => PilotProjection.counterMeanQ box
      (fun t => NativePilot.recordEquiv (GridPatch.nativeGridEquiv C (2*m) d r hN
        (TwoColor.offset C m d i.1 i.2)) (Ω axis t))) τ (words i h Ω box)=true) :
    (law C m d r (PilotVector.pilotCountQ ((2*C)^d) (failureShare d δ) τ) n hN a b c k hz words).expect
      (fun h => if (ε : ℝ)< |(valueQ p0 h : ℝ)-TwoColor.fullTarget d r a b c k| then (1 : ℝ) else 0)≤(δ : ℝ) := by
  exact Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress.FunctionalProgram.trained_confidence C m d r hN hd a b c k hz p0 hp δ τ ε hδ hτ hτ1 hbudget n hcount words hcheck
end

section
open Qatlib.Concepts.SpinorSampling.Adaptive Qatlib.Foundations.ProbabilityCore.Concentration Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress
open Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress.FunctionalProgram
open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open RetainedSpin FiniteAxisWord UniformMatching

/-- Complete fixed-source statement `SCWFPreliminary.PartialAddress.FunctionalProgram.unrotated_confidence`; every original binder, hypothesis, and output is retained. -/
theorem complete_PartialAddressFunctional_unrotated_confidence (C m d r : ℕ) [NeZero C] [NeZero m] [NeZero (2*m)] [NeZero (C*(2*m))]
    (hN : 2^r=C*(2*m)*2) (hd : 0<d) (a b c k : (Fin d → Fin (2^r)) → ℝ)
    (hz : ∀ x,a x^2+b x^2+c x^2+k x^2=1) (p0 : ℚ)
    (hp : ∀ j,bellMean a b c k (periodicDoubleShift d (2^r) j)≤(p0 : ℝ))
    (δ ε : ℚ) (hδ : 0<δ) (n : ℕ)
    (hcount : checkedXYZCountQ ((2^r)^d) (1/2) (ε/(d : ℚ)) (failureShare d δ)=some n) :
    (law C m d r 0 n hN a b c k hz (fun _ _ _ _ => [])).expect
      (fun h => if (ε : ℝ)< |(valueQ p0 h : ℝ)-TwoColor.fullTarget d r a b c k| then (1 : ℝ) else 0)≤(δ : ℝ) := by
  exact Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress.FunctionalProgram.unrotated_confidence C m d r hN hd a b c k hz p0 hp δ ε hδ n hcount
end

section
open Qatlib.Concepts.SpinorSampling.Adaptive Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress
open Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress.CountMap
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress.UniformMatching
open scoped BigOperators
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Complete fixed-source statement `SCWFPreliminary.PartialAddress.CountMap.sparse_value_eq_dense`; every original binder, hypothesis, and output is retained. -/
theorem complete_PartialAddressCountMap_sparse_value_eq_dense {n : ℕ} (ω : Fin n → GlobalRecord E) :
    sparseCountValueQ ω=countValueQ ω := by
  exact Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress.CountMap.sparse_value_eq_dense ω
end

section
open Qatlib.Concepts.SpinorSampling.Adaptive Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress
open Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress.PilotProjection
open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
variable {B A : Type*} [Fintype B] [Fintype A] [Nonempty B] [Nonempty A]
  [DecidableEq B] [DecidableEq A]

omit [DecidableEq A] in
/-- Complete fixed-source statement `SCWFPreliminary.PartialAddress.PilotProjection.counter_mean_risk`; every original binder, hypothesis, and output is retained. -/
theorem complete_PartialAddressPilotProjection_counter_mean_risk (m : B × A → ℝ) (hm : ∀ x,|m x| ≤ 1) (b : B) (n : ℕ) :
    (∑ ω : Fin n → (B × A) × Bool,(signedRecordLaw m hm).probOf ω*
      ((counterMeanQ b ω : ℝ)-boxMean m b)^2) ≤
      2*(Fintype.card B : ℝ)/((n : ℝ)+1) := by
  exact Qatlib.Concepts.SpinorSampling.Adaptive.PartialAddress.PilotProjection.counter_mean_risk m hm b n
end

end QatlibTests.SCWFAdaptive
