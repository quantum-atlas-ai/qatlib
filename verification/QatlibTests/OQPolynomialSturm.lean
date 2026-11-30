/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays.Public

@[expose] public section


set_option autoImplicit false
noncomputable section
namespace QatlibTests.PolynomialArraysSturm
open Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays
open Polynomial
open RootYunInternal.ActualYunRationalArray RootYunInternal.ActualYunPrimitive
open RootYunInternal.ActualYunPrimitiveContent RootYunInternal.ActualYunContentSupply
open RootYunInternal.ActualYunArrayLoop RootYunInternal.ActualYunContentGuard
open Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays.SourceInput


/-- The complete original contract is consumed with its full generated-domain hypotheses and output. -/
theorem rootSturm_generated_counts (a : List ℚ) (ha : (⟨⟨a.toFinsupp⟩⟩ : ℚ[X])≠0)
    (hd : 0<(⟨⟨a.toFinsupp⟩⟩ : ℚ[X]).natDegree)
    (hlen : a.length=(⟨⟨a.toFinsupp⟩⟩ : ℚ[X]).natDegree+1) :
    ∃ chain,rootSturmChain a=some chain ∧
      ∀ left right : ℚ,left≤right → (⟨⟨a.toFinsupp⟩⟩ : ℚ[X]).eval right≠0 →
        rootSturmVariation chain left=rootSturmVariation chain right+
          ((rootSturmRealRoots a).filter (fun x => (left : ℝ)<x ∧ x<(right : ℝ))).card :=
  Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays.rootSturm_generated_counts a ha hd hlen

/-- The complete original contract is consumed with its full generated-domain hypotheses and output. -/
theorem rootSturm_generated_intervals (a : List ℚ) (ha : (⟨⟨a.toFinsupp⟩⟩ : ℚ[X])≠0)
    (hd : 0<(⟨⟨a.toFinsupp⟩⟩ : ℚ[X]).natDegree)
    (hlen : a.length=(⟨⟨a.toFinsupp⟩⟩ : ℚ[X]).natDegree+1) (bits : ℕ) :
    ∃ fuel result,rootSturmIntervals a bits fuel=some result ∧
      (∀ p∈result,RootSturmGoodInterval a bits p) ∧
      (∀ x∈rootSturmRealRoots a,rootSturmHits result x=1) ∧
      result.Pairwise RootSturmApart ∧ result.Pairwise RootSturmLexLE :=
  Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays.rootSturm_generated_intervals a ha hd hlen bits

end QatlibTests.PolynomialArraysSturm
