/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.AlgebraicOracle.BlackBoxRingHom
import Mathlib.Data.ZMod.Basic

namespace QatlibTests.BlackBoxRingHom

open Qatlib.Concepts.AlgebraicOracle.BlackBoxRingHom

private def source : Encoding (ZMod 6) (ZMod 6 × Bool) where
  finite_codes := inferInstance
  decode := Prod.fst
  surjective_decode x := ⟨(x, false), rfl⟩
  zero := (0, false)
  one := (1, false)
  add x y := (x.1 + y.1, true)
  mul x y := (x.1 * y.1, true)
  equal x y := decide (x.1 = y.1)
  decode_zero := rfl
  decode_one := rfl
  decode_add _ _ := rfl
  decode_mul _ _ := rfl
  equal_spec _ _ := decide_eq_true_iff

private def target : Encoding (ZMod 3) (ZMod 3) where
  finite_codes := inferInstance
  decode := id
  surjective_decode := Function.surjective_id
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  equal x y := decide (x = y)
  decode_zero := rfl
  decode_one := rfl
  decode_add _ _ := rfl
  decode_mul _ _ := rfl
  equal_spec _ _ := decide_eq_true_iff

private def reduce : ZMod 6 →+* ZMod 3 :=
  ZMod.castHom (show 3 ∣ 6 by decide) (ZMod 3)

private def encodedReduce : EncodedHom source target reduce where
  run x := reduce x.1
  decode_run _ := rfl

example : kernelMember encodedReduce (3, true) = true := by decide
example : kernelMember encodedReduce (2, false) = false := by decide
example : imageEqual encodedReduce (1, false) (4, true) = true := by decide
example : source.equal (2, true) (2, false) = true := by decide

example :
    multiplicationQuery source (Prod.fst : ZMod 6 × Bool → ZMod 6) ((2, true), (5, false), 0) =
      ((2, true), (5, false), 4) := by decide

example :
    (evaluateComp source (2, true) [(1, false), (2, true)] [(3, true), (1, false)]).2.withInverses
      = 16 := by decide

example :
    target.decode (evaluate target (encodedReduce.run (2, true))
      ([(3, true), (1, false)].map encodedReduce.run)).1 =
        reduce (source.decode (evaluate source (2, true) [(3, true), (1, false)]).1) :=
  (evaluate_hom encodedReduce _ _).1

end QatlibTests.BlackBoxRingHom
