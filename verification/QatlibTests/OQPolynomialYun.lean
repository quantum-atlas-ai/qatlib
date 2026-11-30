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
namespace QatlibTests.PolynomialArraysYun
open Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays
open Polynomial
open RootYunInternal.ActualYunRationalArray RootYunInternal.ActualYunPrimitive
open RootYunInternal.ActualYunPrimitiveContent RootYunInternal.ActualYunContentSupply
open RootYunInternal.ActualYunArrayLoop RootYunInternal.ActualYunContentGuard
open Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays.SourceInput


/-- The complete original contract is consumed with its full generated-domain hypotheses and output. -/
theorem rootYun_generated_factors (a : List ℚ) (ha : (⟨⟨a.toFinsupp⟩⟩ : ℚ[X])≠0)
    (hd : 0<(⟨⟨a.toFinsupp⟩⟩ : ℚ[X]).natDegree) :
    ∃ out,rootYunSquarefreeFactors a=some out ∧
      normalize (⟨⟨a.toFinsupp⟩⟩ : ℚ[X])=
        (out.map (fun f => normalize ((⟨⟨f.1.toFinsupp⟩⟩ : ℤ[X]).map (Int.castRingHom ℚ))^f.2)).prod ∧
      ∀ f∈out,RootYunFactorGood f ∧ f.2≤(⟨⟨a.toFinsupp⟩⟩ : ℚ[X]).natDegree :=
  Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays.rootYun_generated_factors a ha hd

/-- The complete original contract is consumed with its full generated-domain hypotheses and output. -/
theorem rootYun_generated_integer_product (a : List ℤ) (ha : (⟨⟨a.toFinsupp⟩⟩ : ℤ[X])≠0)
    (hd : 0<(⟨⟨a.toFinsupp⟩⟩ : ℤ[X]).natDegree) :
    ∃ (out : List (List ℤ×ℕ)) (c : ℤ),
      rootYunSquarefreeFactors (a.map (fun z : ℤ => (z : ℚ)))=some out ∧
      (c : ℚ)=((⟨⟨a.toFinsupp⟩⟩ : ℤ[X]).map (Int.castRingHom ℚ)).leadingCoeff/
        ((rootYunIntegerProduct out).map (Int.castRingHom ℚ)).leadingCoeff ∧
      c≠0 ∧ (⟨⟨a.toFinsupp⟩⟩ : ℤ[X])=C c*rootYunIntegerProduct out ∧
      ∀ f∈out,RootYunFactorGood f ∧ f.2≤(⟨⟨a.toFinsupp⟩⟩ : ℤ[X]).natDegree ∧
        (⟨⟨f.1.toFinsupp⟩⟩ : ℤ[X]).IsPrimitive :=
  Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays.rootYun_generated_integer_product a ha hd

end QatlibTests.PolynomialArraysYun
