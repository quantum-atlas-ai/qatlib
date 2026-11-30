/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.OutputReadout
public import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointAmplify
public import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.PreparedRepeat
public import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.ExpectedCost

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Qatlib.Foundations.PureStateMath Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol
open scoped BigOperators Classical ComplexOrder
namespace QatlibTests.PreparedSupportRegression

/-- Prepared repetitions realize the product law on their complete execution paths. -/
theorem consume_repeatPrepared_law {D R : ℕ} (O : Bool → QuantumChannel D D) (S : ℝ → Fin R)
    (r : Fin D) (P : Program D R) (n : ℕ) (ω : Fin n → Path P)
    (ρ : Operator D) (hρ : ρ.PosSemidef) (ht : (Matrix.trace ρ).re=1) :
    (pathLaw O S (repeatPrepared r P n) ρ hρ ht).prob (preparedRepeatPath r P n ω)=
      (preparedLaw O S r P).probOf ω := by
  exact Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.repeatPrepared_law O S r P n ω ρ hρ ht

/-- Prepared repetitions charge the sums of the individual query and support costs. -/
theorem consume_repeatPrepared_charge {D R : ℕ} (r : Fin D) (P : Program D R)
    (n : ℕ) (ω : Fin n → Path P) :
    pathCharge (repeatPrepared r P n) (preparedRepeatPath r P n ω)=
      (∑ i : Fin n,(pathCharge P (ω i)).1,∑ i : Fin n,(pathCharge P (ω i)).2) := by
  exact Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.repeatPrepared_charge r P n ω

/-- A majority of 1001 prepared trials has error probability at most one third. -/
theorem consume_programMajority_error {D R : ℕ} (O : Bool → QuantumChannel D D) (S : ℝ → Fin R)
    (r : Fin D) (P : Program D R) (vote : Path P → Bool) (truth : Bool)
    (hmean : 8/15 ≤ (preparedLaw O S r P).expect (Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointAmplify.indicator (fun p => vote p=truth)))
    (ρ : Operator D) (hρ : ρ.PosSemidef) (ht : (Matrix.trace ρ).re=1) :
    (∑ q∈Finset.univ.filter (fun q => programMajority r P vote q≠truth),
      (pathLaw O S (repeatPrepared r P 1001) ρ hρ ht).prob q) ≤ 1/3 := by
  exact Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.programMajority_error O S r P vote truth hmean ρ hρ ht

/-- Repeated constructor readout charges each occurrence of every output query. -/
theorem consume_constructor_repeat_charge {D R : ℕ} (P : Program D R)
    (words : Path P → List (OutputGate D)) (r : Path P → Fin D) (n : ℕ)
    (p : Path P) (ω : Fin n → Fin D) :
    pathCharge (bind P (fun p => repeatReadout R (r p) (words p) n))
      (constructorReadoutEquiv P words r n (p,ω))=
      ((pathCharge P p).1+n*wordQueries (words p),(pathCharge P p).2) := by
  exact Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.constructor_repeat_charge P words r n p ω

/-- A reset followed by a linear operation factors its output trace through the input trace. -/
theorem consume_reset_follow_trace {D : ℕ} (r : Fin D) (ρ : Operator D)
    (L : Operator D →ₗ[ℂ] Operator D) :
    Matrix.trace (L ((resetChannel r).map ρ))=
      Matrix.trace ρ*Matrix.trace (L (Qatlib.Foundations.PureStateMath.Reflection.outerProduct (Qatlib.Foundations.PureStateMath.Ket r))) := by
  exact Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.reset_follow_trace r ρ L

/-- Pointwise domination of path costs implies domination of their expected costs. -/
theorem consume_expectedCost_mono {D R : ℕ} (O : Bool → QuantumChannel D D) (S : ℝ → Fin R)
    (r0 : Fin D) (P : Program D R) (use use' : Path P → ℕ) (hle : ∀ p,use p ≤ use' p) :
    expectedCost O S r0 P use ≤ expectedCost O S r0 P use' := by
  exact Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.expectedCost_mono O S r0 P use use' hle

/-- A bound on total path cost bounds both program charges and readout usage. -/
theorem consume_pathTotalCost_caps {D R : ℕ} (P : Program D R) (use : Path P → ℕ) (K : ℕ)
    (p : Path P) (h : pathTotalCost P use p ≤ K) : withinBudget P K K p ∧ use p ≤ K := by
  exact Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.pathTotalCost_caps P use K p h

/-- Both supplied query modes remain charged even when their matrix effects cancel. -/
theorem two_query_occurrences_paid {D : ℕ} :
    wordQueries ([OutputGate.query false, OutputGate.query true] : List (OutputGate D)) = 2 := rfl

/-- An empty repetition executes no constructor or output queries. -/
theorem empty_prepared_repeat_charge {D R : ℕ} (r : Fin D) (P : Program D R) :
    pathCharge (repeatPrepared r P 0) () = (0, 0) := rfl

end QatlibTests.PreparedSupportRegression
