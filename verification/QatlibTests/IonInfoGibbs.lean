/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.IonInfoFt18.MainResults.GibbsWitness

/-! # Ordinary import checks for the finite Gibbs comparison -/

open scoped BigOperators
open Qatlib.Papers.IonInfoFt18.MainResults.GibbsWitness

set_option autoImplicit false
set_option warningAsError true

example :
    joint 0 0 = 1 / 2 ∧ Real.exp (-pointInfo 0 0) = 7 / 9 ∧
      Real.exp (workExponent 0 0) = 1 :=
  mismatch

example : pointInfo 0 0 ≠ -workExponent 0 0 :=
  info_ne_work

example :
    (∑ n : Fin 2, ∑ m : Fin 2, joint n m * Real.exp (-pointInfo n m)) = 1 ∧
    (∑ n : Fin 2, ∑ m : Fin 2, joint n m * Real.exp (workExponent n m)) = 1 :=
  both_means

example :
    Real.exp (Real.log ((∑ n : Fin 2, gibbs n * zxOverlap n 1 ^ 2)) -
      Real.log (zxOverlap 0 1 ^ 2)) = 1 ∧
      Real.exp (workExponent 0 1) = 1 / 2 :=
  zx_mismatch

#print axioms amp_orthogonal
#print axioms info_ne_work
#print axioms both_means
#print axioms info_mean
#print axioms zx_mismatch
