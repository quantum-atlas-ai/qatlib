/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ZeroSumImran24.MainResults.OlsonGenerators

@[expose] public section


set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.FiniteGroupAlg.CharP
open Qatlib.Papers.ZeroSumImran24.MainResults

example : CharP (MonoidAlgebra (ZMod 3) ℕ) 3 := charP_monoidAlgebra

example : CharP (AddMonoidAlgebra (ZMod 5) ℤ) 5 := charP_addMonoidAlgebra

example : CharP (AddMonoidAlgebra (ZMod 0) ℤ) 0 := charP_addMonoidAlgebra

example (g : Fin 2 → ZMod 3) :
    (AddMonoidAlgebra.of' (ZMod 3) (Fin 2 → ZMod 3) g - 1) ^ 3 = 0 :=
  olsonGenerator_pow_eq_zero 3 2 g

example : (AddMonoidAlgebra.of' (ZMod 3) (ZMod 3) 0 - 1) ^ 3 = 0 :=
  of'_sub_one_pow_eq_zero 0 (by simp)

example : (2 : ZMod 3) ≠ 0 := by decide
