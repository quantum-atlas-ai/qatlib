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
namespace QatlibTests.PolynomialArraysProjection
open Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays
open Polynomial
open RootYunInternal.ActualYunRationalArray RootYunInternal.ActualYunPrimitive
open RootYunInternal.ActualYunPrimitiveContent RootYunInternal.ActualYunContentSupply
open RootYunInternal.ActualYunArrayLoop RootYunInternal.ActualYunContentGuard
open Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays.SourceInput


/-- The complete original contract is consumed with its full generated-domain hypotheses and output. -/
theorem rootProjection_gaussian_value (N : ℕ) (A : Matrix (Fin N) (Fin N) ℚ) :
    rootProjectionGaussian N A=A.det :=
  Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays.rootProjection_gaussian_value N A

/-- The complete original contract is consumed with its full generated-domain hypotheses and output. -/
theorem rootProjection_fixed_resultant_value (a b : List ℚ) (m n : ℕ)
    (ha : a.length ≤ m+1) (hb : b.length ≤ n+1) :
    rootProjectionFixedResultant a b m n=(⟨⟨a.toFinsupp⟩⟩ : ℚ[X]).resultant (⟨⟨b.toFinsupp⟩⟩ : ℚ[X]) m n :=
  Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays.rootProjection_fixed_resultant_value a b m n ha hb

/-- The complete original contract is consumed with its full generated-domain hypotheses and output. -/
theorem rootProjection_interpolate_exact (P : ℚ[X]) (values : List ℚ)
    (hd : P.natDegree < values.length)
    (hv : ∀ i : Fin values.length,values.getD i.val 0=P.eval (i.val : ℚ)) :
    ∃ result,rootProjectionInterpolate values=some result ∧ (⟨⟨result.toFinsupp⟩⟩ : ℚ[X])=P :=
  Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays.rootProjection_interpolate_exact P values hd hv

/-- The complete original contract is consumed with its full generated-domain hypotheses and output. -/
theorem rootProjection_generated_integral_values (F G : ℤ[X][X]) (m n D : ℕ)
    (hFm : F.natDegree ≤ m) (hGn : G.natDegree ≤ n) (hm : m ≤ D) (hn : n ≤ D)
    (hF : ∀ k,(F.coeff k).natDegree ≤ D) (hG : ∀ k,(G.coeff k).natDegree ≤ D) :
    ∃ result,rootProjectionBivariateValues F G m n D=some result ∧
      (⟨⟨result.toFinsupp⟩⟩ : ℚ[X])=(F.resultant G m n).map (Int.castRingHom ℚ) ∧
      ∀ j : ℕ,(result.getD j 0).den=1 :=
  Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays.rootProjection_generated_integral_values F G m n D hFm hGn hm hn hF hG

/-- The complete original contract is consumed with its full generated-domain hypotheses and output. -/
theorem rootProjection_generated_integer_resultant (F G : ℤ[X][X]) (m n D : ℕ)
    (hFm : F.natDegree ≤ m) (hGn : G.natDegree ≤ n) (hm : m ≤ D) (hn : n ≤ D)
    (hF : ∀ k,(F.coeff k).natDegree ≤ D) (hG : ∀ k,(G.coeff k).natDegree ≤ D)
    (hres : F.resultant G m n ≠ 0) :
    ∃ result,rootProjectionFromBivariate F G m n D=some result ∧
      (⟨⟨result.toFinsupp⟩⟩ : ℤ[X])=F.resultant G m n :=
  Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays.rootProjection_generated_integer_resultant F G m n D hFm hGn hm hn hF hG hres

/-- The complete original contract is consumed with its full generated-domain hypotheses and output. -/
theorem rootProjection_generated_arrays (cs : List ℤ) (D : ℕ) (hlen : cs.length=D+1)
    (hD : 0 < D) (hlead : cs.getD D 0 ≠ 0) :
    ∃ rx ry,rootProjectionFromIntegerList cs=(some rx,some ry) ∧
      RootProjectionArrayGood cs rx Complex.re ∧ RootProjectionArrayGood cs ry Complex.im :=
  Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays.rootProjection_generated_arrays cs D hlen hD hlead

/-- The complete original contract is consumed with its full generated-domain hypotheses and output. -/
theorem rootProjection_generated_axes (cs : List ℤ) (D bits : ℕ) (hlen : cs.length=D+1)
    (hD : 0 < D) (hlead : cs.getD D 0 ≠ 0) :
    ∃ fuelX fuelY rx ry ix iy,rootProjectionFromIntegerList cs=(some rx,some ry) ∧
      rootProjectionAxesIntervals cs bits fuelX fuelY=some (ix,iy) ∧
      (∀ p∈ix,RootSturmGoodInterval (rx.map (fun z : ℤ => (z : ℚ))) bits p) ∧
      (∀ p∈iy,RootSturmGoodInterval (ry.map (fun z : ℤ => (z : ℚ))) bits p) ∧
      (∀ x∈rootSturmRealRoots (rx.map (fun z : ℤ => (z : ℚ))),rootSturmHits ix x=1) ∧
      (∀ y∈rootSturmRealRoots (ry.map (fun z : ℤ => (z : ℚ))),rootSturmHits iy y=1) ∧
      ix.Pairwise RootSturmApart ∧ iy.Pairwise RootSturmApart ∧
      ix.Pairwise RootSturmLexLE ∧ iy.Pairwise RootSturmLexLE ∧
      ∀ z : ℂ,(rootIntegerListPolynomial cs).eval z=0 → rootSturmHits ix z.re=1 ∧ rootSturmHits iy z.im=1 :=
  Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays.rootProjection_generated_axes cs D bits hlen hD hlead

/-- The complete original contract is consumed with its full generated-domain hypotheses and output. -/
theorem rootProjection_generated_cartesian (cs : List ℤ) (D bits : ℕ) (hlen : cs.length=D+1)
    (hD : 0 < D) (hlead : cs.getD D 0 ≠ 0) :
    ∃ fuelX fuelY ix iy,rootProjectionAxesIntervals cs bits fuelX fuelY=some (ix,iy) ∧
      ∀ z : ℂ,(rootIntegerListPolynomial cs).eval z=0 → rootProjectionCartesianHits ix iy z=1 ∧
        ∃ c∈rootProjectionCartesianCenters ix iy,‖rootRationalCoordinate c-z‖ ≤ ((1/(2 : ℚ)^bits : ℚ) : ℝ) :=
  Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays.rootProjection_generated_cartesian cs D bits hlen hD hlead

end QatlibTests.PolynomialArraysProjection
