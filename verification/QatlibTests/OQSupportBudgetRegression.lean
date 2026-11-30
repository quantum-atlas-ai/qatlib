/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.SourceWordTransport
public import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Constructor.TruncatedPromise
public import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Constructor.TranslatedPromise

@[expose] public section

open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Qatlib.Foundations.PureStateMath Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Constructor
open scoped BigOperators Classical ComplexOrder
namespace QatlibTests.SupportBudgetRegression

/-- Decoding answers preserves the weighted sum over translated execution paths. -/
theorem consume_translated_weight_sum {D R R' : ℕ} (decode : ℝ → Fin R' → Fin R)
    (O : Bool → QuantumChannel D D) (S : ℝ → Fin R') (P : Program D R)
    (ρ : Operator D) (f : Path P → ℝ) :
    (∑ q,(Matrix.trace (pathMap O S (translateAnswerMap decode P) q ρ)).re*
      f (translatedPath decode P q))=
    ∑ p,(Matrix.trace (pathMap O (fun a => decode a (S a)) P p ρ)).re*f p := by
  exact Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.translated_weight_sum decode O S P ρ f

/-- The translated program has the same expected path cost under answer decoding. -/
theorem consume_translated_expectedCost {D R R' : ℕ} (decode : ℝ → Fin R' → Fin R)
    (O : Bool → QuantumChannel D D) (S : ℝ → Fin R') (r0 : Fin D) (P : Program D R)
    (use : Path P → ℕ) :
    expectedCost O S r0 (translateAnswerMap decode P) (fun q => use (translatedPath decode P q))=
      expectedCost O (fun a => decode a (S a)) r0 P use := by
  exact Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.translated_expectedCost decode O S r0 P use

/-- Answer decoding transports the complete constructor promise and its output frames. -/
theorem consume_translated_constructorPromise {D R R' : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (decode : ℝ → Fin R' → Fin R)
    (O : Bool → Operator D) (hO : ∀ mode,O mode∈Matrix.unitaryGroup (Fin D) ℂ) (S : ℝ → Fin R')
    (P : Program D R) (words : Path P → List (OutputGate D)) (φ : Path P → I → Fin D)
    (T : Matrix I I ℂ) (τ : ℝ) (r0 : Fin D)
    (hc : constructorPromise O hO (fun a => decode a (S a)) P words φ T τ r0) :
    constructorPromise O hO S (translateAnswerMap decode P)
      (fun q => words (translatedPath decode P q))
      (fun q => φ (translatedPath decode P q)) T τ r0 := by
  exact Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Constructor.translated_constructorPromise decode O hO S P words φ T τ r0 hc

/-- Truncating the expected-cost-bounded constructor yields the stated slack promise. -/
theorem consume_truncated_constructorPromise {D R : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (O : Bool → Operator D) (hO : ∀ mode,O mode∈Matrix.unitaryGroup (Fin D) ℂ) (S : ℝ → Fin R)
    (P : Program D R) (words : Path P → List (OutputGate D)) (φ : Path P → I → Fin D)
    (T : Matrix I I ℂ) (τ : ℝ) (r0 : Fin D) (B : ℝ) (K : ℕ)
    (hc : constructorPromise O hO S P words φ T τ r0)
    (hcost : expectedCost (fun mode => unitaryChannel (O mode) (hO mode)) S r0 P
      (fun p => wordQueries (words p)) ≤ B) (hK : 24*B ≤ (K : ℝ)) :
    slackConstructorPromise O hO S (truncateProgram P K K)
      (truncatedWords P words K) (truncatedFrame P φ r0 K) T τ r0 := by
  exact Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Constructor.truncated_constructorPromise O hO S P words φ T τ r0 B K hc hcost hK

/-- Coordinate words transport the same block encoding to the injected basis frame. -/
theorem consume_coordinateWord_encoding {D : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (φ : I → Fin D) (hφ : Function.Injective φ) (L R : Matrix (Fin D) I ℂ)
    (O : Bool → Operator D) (gs : List (OutputGate D)) (T : Matrix I I ℂ) (α ε : ℝ)
    (hc : BlockEncoding T (wordMatrix O gs) L R α ε) :
    BlockEncoding T (wordMatrix O (coordinateWord φ hφ L R gs)) (basisFrame φ) (basisFrame φ) α ε := by
  exact Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Constructor.coordinateWord_encoding φ hφ L R O gs T α ε hc

/-- Taking the adjoint of a valid source word preserves its exact query count. -/
theorem consume_sourceWord_adjoint_queries {D : ℕ} (cs : List (AdjointStep (Fin D))) (hc : SourceWordValid cs) :
    wordQueries (sourceWord (adjointCircuit cs) (sourceWordValid_adjoint cs hc))=adjointQueryCount cs := by
  exact Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.sourceWord_adjoint_queries cs hc

/-- The coordinate source adjoint has the adjoint matrix and the original query count. -/
theorem consume_coordinate_source_adjoint {D : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (φ : I → Fin D) (hφ : Function.Injective φ) (L R : Matrix (Fin D) I ℂ)
    (O : Bool → Operator D) (hinv : O false=(O true).conjTranspose)
    (cs : List (AdjointStep (Fin D))) (hc : SourceWordValid cs) :
    wordMatrix O (coordinateWord φ hφ R L (sourceWord (adjointCircuit cs) (sourceWordValid_adjoint cs hc)))=
      (wordMatrix O (coordinateWord φ hφ L R (sourceWord cs hc))).conjTranspose ∧
    wordQueries (coordinateWord φ hφ R L (sourceWord (adjointCircuit cs) (sourceWordValid_adjoint cs hc)))=
      adjointQueryCount cs := by
  exact Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Constructor.coordinate_source_adjoint φ hφ L R O hinv cs hc

/-- Safe source-word extraction preserves the complete framed constructor promise. -/
theorem consume_sourceFramedPromise_transport {D R : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (O : Bool → Operator D) (hO : ∀ mode,O mode∈Matrix.unitaryGroup (Fin D) ℂ)
    (hinv : O false=(O true).conjTranspose) (S : ℝ → Fin R)
    (P : Program D R) (cs : Path P → List (AdjointStep (Fin D)))
    (L Rf : Path P → Matrix (Fin D) I ℂ) (T : Matrix I I ℂ) (τ : ℝ) (r0 : Fin D)
    (hc : sourceFramedPromise O hO S P cs L Rf T τ r0) :
    framedPromise O hO S P (fun p => safeSourceWord (cs p)) L Rf T τ r0 := by
  exact Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Constructor.sourceFramedPromise_transport O hO hinv S P cs L Rf T τ r0 hc

/-- Many-to-one decoding is a pushforward, and must not require a path bijection. -/
theorem many_to_one_keeps_distinct_paths {D : ℕ} :
    let decode : ℝ → Fin 2 → Fin 1 := fun _ _ => 0
    let P : Program D 1 := .support 0 (fun _ => .halt)
    ∃ p q : Path (translateAnswerMap decode P), p ≠ q ∧
      translatedPath decode P p = translatedPath decode P q := by
  dsimp only
  refine ⟨⟨0, ()⟩, ⟨1, ()⟩, ?_, rfl⟩
  intro h
  have hh : (0 : Fin 2) = 1 := congrArg Sigma.fst h
  exact (by decide : (0 : Fin 2) ≠ 1) hh

/-- Invalid known source descriptions fall back without deleting their constructor record. -/
theorem invalid_source_keeps_empty_description {D : ℕ}
    (cs : List (AdjointStep (Fin D))) (h : ¬ SourceWordValid cs) : safeSourceWord cs = [] := by
  simp only [safeSourceWord, dite_eq_right h]

end QatlibTests.SupportBudgetRegression
