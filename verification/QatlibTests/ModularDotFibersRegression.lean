/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.IntegerLattice.ModularFibers.ResidueFibers
import Mathlib.Data.Fin.VecNotation

/-!
# Modular dot-product fiber regression

Over the composite modulus twelve, the coefficient row `(-4, 6)` has gcd two.
The tests check its image, kernel, two inhabited fibers, an empty fiber, and
the same arithmetic with negative integer representatives. A second example
uses a primitive row with two nonunit entries over modulus six.
-/

namespace QatlibTests.ModularDotFibersRegression

open Qatlib.Foundations.IntegerLattice.ModularFibers

/-- A row over a composite modulus with image a proper nonzero subgroup. -/
private def row : Fin 2 → ℤ := ![-4, 6]

example : coefficientGcd 12 row = 2 := by decide

example : Nat.card (modularDot 12 row).range = 6 := by
  rw [card_modularDot_range, show coefficientGcd 12 row = 2 by decide]

example : Nat.card (modularDot 12 row).ker = 24 := by
  rw [card_modularDot_ker (by decide), show coefficientGcd 12 row = 2 by decide]
  decide

example : {x // modularDot 12 row x = 2} ≃ {x // modularDot 12 row x = 6} :=
  modularDotFiberEquiv row ![1, 1] ![0, 1] (by decide) (by decide)

example : coefficientGcd 12 row = coefficientGcd 12 ![8, -6] :=
  coefficientGcd_eq_of_intCast_eq (N := 12) (by decide)

example : modularDot 12 (fun i => ((![8, 6] : Fin 2 → ZMod 12) i).val) ![1, 1] = 2 := by
  rw [modularDot_canonical_apply]
  decide

example : (3 : ZMod 12) ∉ (modularDot 12 row).range := by
  rw [mem_modularDot_range_iff]
  decide

example : ∃ x, modularDot 12 row x = ((-10 : ℤ) : ZMod 12) :=
  (intCast_mem_modularDot_range_iff row (-10)).mpr (by decide)

example : Nat.card {x // modularDot 12 row x = ((-10 : ℤ) : ZMod 12)} = 24 := by
  rw [card_modularDot_fiber (by decide), ite_eq_left (by decide),
    show coefficientGcd 12 row = 2 by decide]
  decide

example : Nat.card {x // modularDot 12 row x = ((-9 : ℤ) : ZMod 12)} = 0 := by
  rw [card_modularDot_fiber (by decide), ite_eq_right (by decide)]

/-- Two signed rows whose difference is the nonprimitive row `(-4, 6)`. -/
private def firstRow : Fin 2 → ℤ := ![-3, 7]

/-- The second signed row has a unit in each coordinate. -/
private def secondRow : Fin 2 → ℤ := ![1, 1]

example :
    Nat.card {x // modularDot 12 firstRow x = modularDot 12 secondRow x} = 24 := by
  rw [card_modularDot_collisions (by decide),
    show coefficientGcd 12 (firstRow - secondRow) = 2 by decide]
  decide

/-- A primitive row with no unit entry, indexed by a two-element type. -/
private def primitiveRow : Bool → ℤ := fun i => if i then 2 else 3

example : Nat.card {x // modularDot 6 primitiveRow x = ((1 : ℤ) : ZMod 6)} = 6 := by
  rw [card_modularDot_fiber (by decide), ite_eq_left (by decide),
    show coefficientGcd 6 primitiveRow = 1 by decide]
  decide

example : Nat.card ((modularDot 12 (fun _ : Fin 2 => 0)).ker) = 144 := by
  rw [card_modularDot_ker (by decide), show coefficientGcd 12 (fun _ : Fin 2 => 0) = 12 by decide]
  decide

end QatlibTests.ModularDotFibersRegression
