/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.MatProdVerify04.MainResults.ProductVerification

set_option warningAsError true

namespace QatlibTests.Papers.MatProdVerify04

open Qatlib.Papers.MatProdVerify04.MainResults
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.WalkSearch.ProjectorCS

/-- A correct three-by-three product is accepted by the constructed trial verifier. -/
example : ∃ p : FinDist Bool,
    p.probEvent (L := 128) (fun flags => ∀ i, flags i = false) = 1 := by
  let Z : Matrix (Fin 3) (Fin 3) ℕ := 0
  obtain ⟨j, U, hU, _, hL, he, _, _⟩ :=
    product_verification_correct_and_counted (k := 1) Z Z Z (by decide) (by decide) (by decide)
  exact ⟨productRejectionTrial U (incorrectWindows Z Z Z) j hU hL, he (by simp [Z])⟩

/-- The same verifier rejects a wrong three-by-three product with probability at least two thirds. -/
example : ∃ p : FinDist Bool,
    p.probEvent (L := 128) (fun flags => ∀ i, flags i = false) ≤ 1 / 3 := by
  let Z : Matrix (Fin 3) (Fin 3) ℕ := 0
  let C : Matrix (Fin 3) (Fin 3) ℕ := 1
  have hne : Z * Z ≠ C := by
    intro he
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℕ => M 0 0) he
    simp [Z, C] at h
  obtain ⟨j, U, hU, _, hL, _, he, _⟩ :=
    product_verification_correct_and_counted (k := 1) Z Z C (by decide) (by decide) (by decide)
  exact ⟨productRejectionTrial U (incorrectWindows Z Z C) j hU hL, he hne⟩

end QatlibTests.Papers.MatProdVerify04
