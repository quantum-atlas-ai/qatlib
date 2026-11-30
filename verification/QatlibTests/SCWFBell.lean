/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.SpinorSampling.Retained.RetainedBellPGF
public import Qatlib.Concepts.SpinorSampling.Retained.RetainedBellPooling
public import Qatlib.Concepts.SpinorSampling.Retained.RetainedBellLowMean
public import Qatlib.Concepts.SpinorSampling.Retained.RetainedBellTail
public import Qatlib.Concepts.SpinorSampling.Retained.RetainedBellUnconditional
public import Qatlib.Concepts.SpinorSampling.Retained.RetainedBellSparseTail
public import Qatlib.Concepts.SpinorSampling.Retained.RetainedBellDenseTail
public import Qatlib.Concepts.SpinorSampling.Retained.RetainedBellPlanConfidence
public import Qatlib.Concepts.SpinorSampling.Retained.RetainedBellPlanBounds
public import Qatlib.Concepts.SpinorSampling.Retained.LowSpinAccounting

@[expose] public section


open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace QatlibTests.SCWFBell

section
open Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SketchArith.SketchBuild
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped BigOperators Classical
open Matched
variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] {n m : ℕ}

omit [Fintype S] [Nonempty S] in
/-- Complete fixed-source statement `SCWFPreliminary.RetainedSpin.native_matched_pgf`; every original binder, hypothesis, and output is retained. -/
theorem complete_RetainedBellPGF_native_matched_pgf (a b c k : S → ℝ) (hz : ∀ x,a x^2+b x^2+c x^2+k x^2=1)
    (J : Fin n → S) (K : Fin m → S) (τ : S → S) (hτ : Function.Injective τ) (u : ℝ) :
    (nativeMatchedLaw a b c k hz J K τ hτ).expect (fun z => u^(hitCount z))=
      ∏ x ∈ matchedSites J K τ,(1+bellProbability (complexSpinor a b c k x)
        (complexSpinor a b c k (τ x))*(u-1)) := by
  exact Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin.native_matched_pgf a b c k hz J K τ hτ u
end

section
open Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SketchArith.SketchBuild
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped BigOperators Classical
open Matched
variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] {n m : ℕ}

/-- Complete fixed-source statement `SCWFPreliminary.RetainedSpin.observation_stratum_address_pgf`; every original binder, hypothesis, and output is retained. -/
theorem complete_RetainedBellPGF_observation_stratum_address_pgf (a b c k : S → ℝ)
    (hz : ∀ x,a x^2+b x^2+c x^2+k x^2=1) (τ : Equiv.Perm S) (r : ℕ) (u : ℝ) :
    observationStratumPGF (n:=n) (m:=m) a b c k hz τ r u=
      ∑ z ∈ (Finset.univ : Finset ((Fin n → S) × (Fin m → S))).filter
        (fun z => (matchedSites z.1 z.2 τ).card=r),pairAddressMass z*
          ∏ x ∈ matchedSites z.1 z.2 τ,(1+bellProbability (complexSpinor a b c k x)
            (complexSpinor a b c k (τ x))*(u-1)) := by
  exact Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin.observation_stratum_address_pgf a b c k hz τ r u
end

section
open Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SketchArith.SketchBuild
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped BigOperators Classical
open Matched
variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] {n m K : ℕ}

omit [Fintype S] [Nonempty S] in
/-- Complete fixed-source statement `SCWFPreliminary.RetainedSpin.pooled_zero_matches`; every original binder, hypothesis, and output is retained. -/
theorem complete_RetainedBellPooling_pooled_zero_matches (τ : S → S) (ω : Fin K → CohortObservation n m τ)
    (h : pooledMatches τ ω=0) : pooledMeanQ τ ω=0 := by
  exact Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin.pooled_zero_matches τ ω h
end

section
open Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SketchArith.SketchBuild
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped BigOperators Classical
open Matched
variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] {n m K : ℕ}

/-- Complete fixed-source statement `SCWFPreliminary.RetainedSpin.pooled_centered_stratum_mgf`; every original binder, hypothesis, and output is retained. -/
theorem complete_RetainedBellPooling_pooled_centered_stratum_mgf (a b c k : S → ℝ)
    (hz : ∀ x,a x^2+b x^2+c x^2+k x^2=1) (τ : Equiv.Perm S)
    (ρ : Fin K → ℕ) (pbar t : ℝ) :
    pooledCenteredStratumMGF (n:=n) (m:=m) a b c k hz τ ρ pbar t=
      Real.exp (-t*(∑ j : Fin K,(ρ j : ℝ))*pbar)*
        pooledStratumPGF (n:=n) (m:=m) a b c k hz τ ρ (Real.exp t) := by
  exact Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin.pooled_centered_stratum_mgf a b c k hz τ ρ pbar t
end

section
open Qatlib.Foundations.ProbabilityCore.Concentration Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SketchArith.SketchBuild
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped BigOperators Classical
open Matched
variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
variable {n m K : ℕ}

/-- Complete fixed-source statement `SCWFPreliminary.RetainedSpin.pooled_centered_low_mean_mgf`; every original binder, hypothesis, and output is retained. -/
theorem complete_RetainedBellLowMean_pooled_centered_low_mean_mgf (a b c k : S → ℝ)
    (hz : ∀ x,a x^2+b x^2+c x^2+k x^2=1) (τ : Equiv.Perm S)
    (ρ : Fin K → ℕ) (t : ℝ) :
    pooledCenteredStratumMGF (n:=n) (m:=m) a b c k hz τ ρ (bellMean a b c k τ) t≤
      (∏ j : Fin K,matchedCardEventMass τ n m (ρ j))*
        Real.exp ((∑ j : Fin K,(ρ j : ℝ))*bellMean a b c k τ*(Real.exp t-1-t)) := by
  exact Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin.pooled_centered_low_mean_mgf a b c k hz τ ρ t
end

section
open Qatlib.Foundations.ProbabilityCore.Concentration Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SketchArith.SketchBuild
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped BigOperators Classical
open Matched
variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] {n m K : ℕ}

/-- Complete fixed-source statement `SCWFPreliminary.RetainedSpin.pooled_stratum_low_mean_tail`; every original binder, hypothesis, and output is retained. -/
theorem complete_RetainedBellTail_pooled_stratum_low_mean_tail (a b c k : S → ℝ)
    (hz : ∀ x,a x^2+b x^2+c x^2+k x^2=1) (τ : Equiv.Perm S)
    (ρ : Fin K → ℕ) (ε : ℝ) (hε : 0<ε) :
    pooledStratumBadMass (n:=n) (m:=m) a b c k hz τ ρ ε≤
      2*(∏ j : Fin K,matchedCardEventMass τ n m (ρ j))*
        Real.exp (-(∑ j : Fin K,(ρ j : ℝ))*ε^2/(4*(bellMean a b c k τ+ε))) := by
  exact Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin.pooled_stratum_low_mean_tail a b c k hz τ ρ ε hε
end

section
open Qatlib.Foundations.ProbabilityCore.Concentration Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators Classical
open Matched
variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] {n m K : ℕ}

/-- Complete fixed-source statement `SCWFPreliminary.RetainedSpin.pooled_unconditional_tail`; every original binder, hypothesis, and output is retained. -/
theorem complete_RetainedBellUnconditional_pooled_unconditional_tail (a b c k : S → ℝ)
    (hz : ∀ x,a x^2+b x^2+c x^2+k x^2=1) (τ : Equiv.Perm S)
    (p₀ ε r₀ : ℝ) (hmean : bellMean a b c k τ≤p₀) (hε : 0<ε) :
    pooledBadMass (n:=n) (m:=m) (K:=K) a b c k hz τ ε≤
      pooledSmallMass (n:=n) (m:=m) (K:=K) a b c k hz τ r₀+
        2*Real.exp (-r₀*ε^2/(4*(p₀+ε))) := by
  exact Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin.pooled_unconditional_tail a b c k hz τ p₀ ε r₀ hmean hε
end

section
open Qatlib.Foundations.ProbabilityCore.Concentration Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators Classical
open Matched
variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] {n m : ℕ}

/-- Complete fixed-source statement `SCWFPreliminary.RetainedSpin.clipped_pooled_sparse_tail`; every original binder, hypothesis, and output is retained. -/
theorem complete_RetainedBellSparseTail_clipped_pooled_sparse_tail (a b c k : S → ℝ)
    (hz : ∀ x,a x^2+b x^2+c x^2+k x^2=1) (τ : Equiv.Perm S)
    (hn0 : 0<n) (hn : n≤Fintype.card S) (hm : m≤Fintype.card S)
    (p₀ : ℚ) (ε : ℝ) (hmean : bellMean a b c k τ≤(p₀ : ℝ)) (hε : 0<ε) :
    (freshObservationBlocks (n:=n) (m:=m) a b c k hz τ 1).expect
      (fun ω => if ε< |(clippedPooledMeanQ p₀ τ ω : ℝ)-bellMean a b c k τ| then 1 else 0)≤
        2*Real.exp (-(n : ℝ)*(m : ℝ)/(32*(Fintype.card S : ℝ)))+
          2*Real.exp (-((n : ℝ)*(m : ℝ)/(32*(Fintype.card S : ℝ)))*ε^2/
            (4*((p₀ : ℝ)+ε))) := by
  exact Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin.clipped_pooled_sparse_tail a b c k hz τ hn0 hn hm p₀ ε hmean hε
end

section
open Qatlib.Foundations.ProbabilityCore.Concentration Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.SketchArith.SketchBuild
open scoped BigOperators Classical
open Matched
variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]

/-- Complete fixed-source statement `SCWFPreliminary.RetainedSpin.clipped_pooled_dense_tail`; every original binder, hypothesis, and output is retained. -/
theorem complete_RetainedBellDenseTail_clipped_pooled_dense_tail (a b c k : S → ℝ)
    (hz : ∀ x,a x^2+b x^2+c x^2+k x^2=1) (τ : Equiv.Perm S) (K : ℕ)
    (p₀ : ℚ) (ε : ℝ) (hmean : bellMean a b c k τ≤(p₀ : ℝ)) (hε : 0<ε) :
    (freshObservationBlocks (n:=Fintype.card S) (m:=Fintype.card S) a b c k hz τ K).expect
      (fun ω => if ε< |(clippedPooledMeanQ p₀ τ ω : ℝ)-bellMean a b c k τ| then 1 else 0)≤
        Real.exp (-(K : ℝ)*(Fintype.card S : ℝ)/64)+
          2*Real.exp (-((K : ℝ)*(Fintype.card S : ℝ)/8)*ε^2/(4*((p₀ : ℝ)+ε))) := by
  exact Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin.clipped_pooled_dense_tail a b c k hz τ K p₀ ε hmean hε
end

section
open Qatlib.Foundations.ProbabilityCore.Concentration Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators Classical
open Matched
variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]

/-- Complete fixed-source statement `SCWFPreliminary.RetainedSpin.bell_plan_confidence`; every original binder, hypothesis, and output is retained. -/
theorem complete_RetainedBellPlanConfidence_bell_plan_confidence (side : ℕ) (a b c k : S → ℝ)
    (hz : ∀ x,a x^2+b x^2+c x^2+k x^2=1) (τ : Equiv.Perm S)
    (p ε δ : ℚ) (hp : 0≤p) (hp1 : p≤1/2) (hε : 0<ε)
    (hδ : 0<δ) (hδ1 : δ<1) (hmean : bellMean a b c k τ≤(p : ℝ))
    (hidentity : side≤2 → τ=Equiv.refl S) :
    let q := bellPlanQ side (Fintype.card S) p ε δ
    (freshObservationBlocks (n:=q.records) (m:=q.records) a b c k hz τ q.blocks).expect
      (fun ω => if (ε : ℝ)< |(plannedBellMeanQ q τ ω : ℝ)-bellMean a b c k τ|
        then 1 else 0)≤(δ : ℝ) := by
  exact Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin.bell_plan_confidence side a b c k hz τ p ε δ hp hp1 hε hδ hδ1 hmean hidentity
end

section
open Qatlib.Foundations.ProbabilityCore.Concentration Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Matched

/-- Complete fixed-source statement `SCWFPreliminary.RetainedSpin.bell_plan_copies_upper`; every original binder, hypothesis, and output is retained. -/
theorem complete_RetainedBellPlanBounds_bell_plan_copies_upper (side M : ℕ) (hM : 0<M) (p ε δ : ℚ)
    (hp : 0≤p) (hε : 0<ε) :
    ((bellPlanQ side M p ε δ).copies : ℝ)≤
      4*(bellStrengthQ p ε δ : ℝ)+
        2*Real.sqrt ((M : ℝ)*(bellStrengthQ p ε δ : ℝ))+2 := by
  exact Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin.bell_plan_copies_upper side M hM p ε δ hp hε
end

section
open Qatlib.Concepts.SpinorSampling.FiniteExecution Qatlib.Foundations.ProbabilityCore.Concentration Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators
open Matched
variable {S : Type} [DecidableEq S] {d : ℕ}

/-- Complete fixed-source statement `SCWFPreliminary.RetainedSpin.bell_executable_eq`; every original binder, hypothesis, and output is retained. -/
theorem complete_LowSpinAccounting_bell_executable_eq (q : BellPlanQ) (τ : Equiv.Perm S)
    (ω : Fin q.blocks → CohortObservation q.records q.records τ) :
    executeBellExecutableQ q τ ω=executePlannedBellQ q τ ω := by
  exact Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin.bell_executable_eq q τ ω
end

end QatlibTests.SCWFBell
