/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.SpinorSampling.Matching.MatchedRecordConditionalTail
public import Qatlib.Concepts.SpinorSampling.Matching.MatchedUnconditionalTail
public import Qatlib.Concepts.SpinorSampling.Matching.MatchedMassPositivity
public import Qatlib.Concepts.SpinorSampling.Matching.MatchedIntersectionConcentration

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace QatlibTests.SCWFMatching

section
open Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model
open Qatlib.Concepts.SpinorSampling.Matching.Matched
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SketchArith.SketchBuild
open scoped BigOperators
variable {S : Type} [Fintype S] [DecidableEq S]

/-- Complete fixed-source statement `SCWFPreliminary.Matched.matched_record_conditional_tail`; every original binder, hypothesis, and output is retained. -/
theorem complete_MatchedRecordConditionalTail_matched_record_conditional_tail [Nonempty S]
    (τ : Equiv.Perm S) {n m k : ℕ} (hk0 : 0 < k)
    (hkn : k ≤ n) (hkm : k ≤ m) (hkS : k ≤ Fintype.card S)
    (a b : S → ℝ) (ha : ∀ x, |a x| ≤ 1) (hb : ∀ x, |b x| ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    matchedRecordConditionalBadMass τ (n:=n) (m:=m) (k:=k) a b ha hb
      (setAverage Finset.univ (fun x => a x*b (τ x))) ε ≤
        4 * Real.exp (-(k : ℝ)*ε^2/8) := by
  exact Qatlib.Concepts.SpinorSampling.Matching.Matched.matched_record_conditional_tail τ hk0 hkn hkm hkS a b ha hb ε hε
end

section
open Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model
open Qatlib.Concepts.SpinorSampling.Matching.Matched
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SketchArith.SketchBuild
open scoped BigOperators
variable {S : Type} [Fintype S] [Nonempty S] [DecidableEq S]

/-- Complete fixed-source statement `SCWFPreliminary.Matched.signed_matched_unconditional_tail`; every original binder, hypothesis, and output is retained. -/
theorem complete_MatchedUnconditionalTail_signed_matched_unconditional_tail (τ : Equiv.Perm S) (n m : ℕ)
    (hn0 : 0<n) (hm0 : 0<m) (hn : n ≤ Fintype.card S) (hm : m ≤ Fintype.card S)
    (a b : S → ℝ) (ha : ∀ x, |a x|≤1) (hb : ∀ x, |b x|≤1)
    (ε : ℝ) (hε0 : 0<ε) (hε1 : ε≤1) :
    finiteBadMass (productLaw (cohortLaw (signedRecordLaw a ha) n)
      (cohortLaw (signedRecordLaw b hb) m))
      (fun z => (matchedStatisticQ z.1 z.2 τ : ℝ))
      (setAverage Finset.univ (fun x => a x*b (τ x))) ε ≤
      6*Real.exp (-(n : ℝ)*(m : ℝ)*ε^2/(256*(Fintype.card S : ℝ))) := by
  exact Qatlib.Concepts.SpinorSampling.Matching.Matched.signed_matched_unconditional_tail τ n m hn0 hm0 hn hm a b ha hb ε hε0 hε1
end

section
open Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model
open Qatlib.Concepts.SpinorSampling.Matching.Matched
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SketchArith.SketchBuild
open scoped BigOperators
variable {S : Type} [Fintype S] [DecidableEq S]

/-- Complete fixed-source statement `SCWFPreliminary.Matched.matched_fiber_filter_mass_pos`; every original binder, hypothesis, and output is retained. -/
theorem complete_MatchedMassPositivity_matched_fiber_filter_mass_pos [Nonempty S]
    (τ : Equiv.Perm S) (A : Finset S) {k n m : ℕ}
    (hcard : A.card=k) (hk0 : 0 < k) (hkn : k ≤ n) (hkm : k ≤ m) :
    0 < (∑ z ∈ (Finset.univ : Finset ((Fin n → S) × (Fin m → S))).filter
      (fun z => matchedSites z.1 z.2 τ=A), pairAddressMass z) := by
  exact Qatlib.Concepts.SpinorSampling.Matching.Matched.matched_fiber_filter_mass_pos τ A hcard hk0 hkn hkm
end

section
open Qatlib.Concepts.SpinorSampling.Matching Qatlib.Concepts.SpinorSampling.Model
open Qatlib.Concepts.SpinorSampling.Matching.Matched
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SketchArith.SketchBuild
open scoped BigOperators
variable {S : Type} [Fintype S] [Nonempty S] [DecidableEq S]

/-- Complete fixed-source statement `SCWFPreliminary.Matched.signed_matched_intersection_lower_tail`; every original binder, hypothesis, and output is retained. -/
theorem complete_MatchedIntersectionConcentration_signed_matched_intersection_lower_tail (τ : Equiv.Perm S) (n m : ℕ)
    (hn0 : 0<n) (hn : n ≤ Fintype.card S) (hm : m ≤ Fintype.card S)
    (a b : S → ℝ) (ha : ∀ x, |a x|≤1) (hb : ∀ x, |b x|≤1) :
    (productLaw (cohortLaw (signedRecordLaw a ha) n)
      (cohortLaw (signedRecordLaw b hb) m)).expect (fun z =>
        if ((matchedSites (fun i => (z.1 i).1) (fun i => (z.2 i).1) τ).card : ℝ)<
          (n : ℝ)*(m : ℝ)/(32*(Fintype.card S : ℝ)) then 1 else 0) ≤
      2*Real.exp (-(n : ℝ)*(m : ℝ)/(32*(Fintype.card S : ℝ))) := by
  exact Qatlib.Concepts.SpinorSampling.Matching.Matched.signed_matched_intersection_lower_tail τ n m hn0 hn hm a b ha hb
end

end QatlibTests.SCWFMatching
