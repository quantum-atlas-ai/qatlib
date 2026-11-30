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
namespace QatlibTests.PolynomialArraysFuel
open Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays
open Polynomial
open RootYunInternal.ActualYunRationalArray RootYunInternal.ActualYunPrimitive
open RootYunInternal.ActualYunPrimitiveContent RootYunInternal.ActualYunContentSupply
open RootYunInternal.ActualYunArrayLoop RootYunInternal.ActualYunContentGuard
open Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays.SourceInput


/-- The complete original contract is consumed with its full generated-domain hypotheses and output. -/
theorem rootSturm_integer_numeric_search (a : List ℤ)
    (ha : (⟨⟨(a.map (fun z : ℤ => (z : ℚ))).toFinsupp⟩⟩ : ℚ[X])≠0)
    (hd : 0<(⟨⟨(a.map (fun z : ℤ => (z : ℚ))).toFinsupp⟩⟩ : ℚ[X]).natDegree)
    (hlen : (a.map (fun z : ℤ => (z : ℚ))).length=
      (⟨⟨(a.map (fun z : ℤ => (z : ℚ))).toFinsupp⟩⟩ : ℚ[X]).natDegree+1) (bits : ℕ) :
    let A := a.map (fun z : ℤ => (z : ℚ))
    let result := rootSturmSearchedIntervals A ha hd hlen bits
    rootSturmSearchedFuel A ha hd hlen bits≤rootSturmNumericFuel a bits ∧
      rootSturmIntervals A bits (rootSturmNumericFuel a bits)=some result ∧
      (∀ p∈result,RootSturmGoodInterval A bits p) ∧
      (∀ x∈rootSturmRealRoots A,rootSturmHits result x=1) ∧
      result.Pairwise RootSturmApart ∧ result.Pairwise RootSturmLexLE :=
  Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays.rootSturm_integer_numeric_search a ha hd hlen bits

/-- The complete original contract is consumed with its full generated-domain hypotheses and output. -/
theorem rootSturm_numeric_fuel_formula (a : List ℤ) (bits : ℕ) :
    let D := a.length-1
    let H := (a.map (fun z => z.natAbs.size)).foldl max 0
    rootSturmNumericFuel a bits=8*D*(H+D*(H+2)+3+
      max bits (D*D*(H+D*(H+2)+2)+1))+1 :=
  Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays.rootSturm_numeric_fuel_formula a bits

/-- The complete original contract is consumed with its full generated-domain hypotheses and output. -/
theorem rootProjection_generated_numeric_axes (cs : List ℤ) (D bits : ℕ)
    (hlen : cs.length=D+1) (hD : 0<D) (hlead : cs.getD D 0≠0) :
    ∃ rx ry ix iy,rootProjectionFromIntegerList cs=(some rx,some ry) ∧
      rootProjectionAxesIntervals cs bits (rootSturmNumericFuel rx bits)
        (rootSturmNumericFuel ry bits)=some (ix,iy) ∧
      (∀ p∈ix,RootSturmGoodInterval (rx.map (fun z : ℤ => (z : ℚ))) bits p) ∧
      (∀ p∈iy,RootSturmGoodInterval (ry.map (fun z : ℤ => (z : ℚ))) bits p) ∧
      (∀ x∈rootSturmRealRoots (rx.map (fun z : ℤ => (z : ℚ))),rootSturmHits ix x=1) ∧
      (∀ y∈rootSturmRealRoots (ry.map (fun z : ℤ => (z : ℚ))),rootSturmHits iy y=1) ∧
      ix.Pairwise RootSturmApart ∧ iy.Pairwise RootSturmApart ∧
      ix.Pairwise RootSturmLexLE ∧ iy.Pairwise RootSturmLexLE ∧
      ∀ z : ℂ,(rootIntegerListPolynomial cs).eval z=0 →
        rootSturmHits ix z.re=1 ∧ rootSturmHits iy z.im=1 :=
  Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays.rootProjection_generated_numeric_axes cs D bits hlen hD hlead

end QatlibTests.PolynomialArraysFuel
