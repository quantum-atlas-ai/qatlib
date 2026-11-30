/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays.Verifier

@[expose] public section


set_option autoImplicit false
noncomputable section
namespace QatlibTests.PolynomialArraysVerifier
open Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays
/-- Accepted raw records preserve every original inside root, with multiplicity, in the returned order. -/
theorem rootProjectionDecodedVerify_returned (target : List ℤ) (bits inside : ℕ) (content : ℤ)
    (records : List RootProjectionFactorRecord) (points : List (ℚ×ℚ))
    (h : rootProjectionDecodedVerify target bits inside content records=some points) :
    ∃ zs : List ℂ,(zs : Multiset ℂ)=(rootIntegerListPolynomial target).roots.filter (fun z => ‖z‖ < 1) ∧
      List.Forall₂ (fun q z => ‖rootRationalCoordinate q‖ < 1 ∧
        ‖rootRationalCoordinate q-z‖ ≤ ((if inside=0 then (0 : ℚ) else 1/(2 : ℚ)^bits) : ℝ)) points zs :=
  Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays.rootProjectionDecodedVerify_returned target bits inside content records points h
end QatlibTests.PolynomialArraysVerifier
