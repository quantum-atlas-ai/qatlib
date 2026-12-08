module

import Qatlib.Papers.ExtForrel26.BentQueries.HiddenAffinePair

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.NonlinBool08.MainResults.BentCore
open Qatlib.Papers.ExtForrel26.BentQueries

example (a : BVec 1 × BVec 1) (h : BVec 1 → ZMod 2) :
    normalizedForrelation (hiddenPrimal (Equiv.refl _) a h)
      (fun y => hiddenDual id a h y + 1) = -1 := by
  rw [hidden_pair_forrelation (Equiv.refl _) id (by intros; rfl), eps_one]
  norm_num

example (a : BVec 1 × BVec 1) (h : BVec 1 → ZMod 2) :
    normalizedForrelation (hiddenPrimal (Equiv.refl _) a h)
      (hiddenDual id a h) = 1 := by
  simpa using hidden_pair_forrelation (Equiv.refl _) id (by intros; rfl) a h 0

example (A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (ZMod 2)) (ha : IsUnit A.det)
    (a : BVec 1 × BVec 1) (h : BVec 1 → ZMod 2) :
    normalizedForrelation (hiddenPrimal (hiddenCoordinates A ha) a h)
      (hiddenDual (inverseTransposeCoordinates A) a h) = 1 := by
  simpa using matrix_hidden_pair_forrelation A ha a h 0
