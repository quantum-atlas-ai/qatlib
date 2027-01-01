/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A symmetric band state with one auxiliary coordinate

These finite Hermite tests concern the coefficient in Eq. (47) of the bush example.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest

open Finset Filter Real Oscillator Hermite Hermite.NumberData
open scoped Topology

variable {n i j k m : ℕ} {a b c d x y z h t : ℝ}
variable {f g : ℕ → ℝ} {P Q : Digits} {A B E F D J : ℤ}
variable {v w : List ℤ} {q : Bool}

/-- The off-diagonal entries joining one pivot to the next four
occupation modes and the auxiliary coordinate. -/
structure Strip where
  /-- Coupling to the first mode. -/
  a : ℤ
  /-- Coupling to the second mode. -/
  b : ℤ
  /-- Coupling to the third mode. -/
  c : ℤ
  /-- Coupling to the fourth mode. -/
  d : ℤ
  /-- Coupling to the auxiliary variable. -/
  z : ℤ

/-- Upper triangle of an integer symmetric form on the four live
occupation variables and a scalar auxiliary variable. -/
structure Block where
  /-- Diagonal entry for a. -/
  aa : ℤ
  /-- Coupling of a and b. -/
  ab : ℤ
  /-- Coupling of a and c. -/
  ac : ℤ
  /-- Coupling of a and d. -/
  ad : ℤ
  /-- Coupling of a and z. -/
  az : ℤ
  /-- Diagonal entry for b. -/
  bb : ℤ
  /-- Coupling of b and c. -/
  bc : ℤ
  /-- Coupling of b and d. -/
  bd : ℤ
  /-- Coupling of b and z. -/
  bz : ℤ
  /-- Diagonal entry for c. -/
  cc : ℤ
  /-- Coupling of c and d. -/
  cd : ℤ
  /-- Coupling of c and z. -/
  cz : ℤ
  /-- Diagonal entry for d. -/
  dd : ℤ
  /-- Coupling of d and z. -/
  dz : ℤ
  /-- Diagonal entry for z. -/
  zz : ℤ

/-- Value of the pivot coupling on the five remaining coordinates. -/
def Strip.value (R : Strip) (a b c d z : ℝ) :=
  R.a*a+R.b*b+R.c*c+R.d*d+R.z*z

/-- Quadratic form with the conventional factor two off the diagonal. -/
def Block.value (M : Block) (a b c d z : ℝ) :=
  M.aa*a^2+M.bb*b^2+M.cc*c^2+M.dd*d^2+M.zz*z^2+
    2*(M.ab*a*b+M.ac*a*c+M.ad*a*d+M.az*a*z+M.bc*b*c+
      M.bd*b*d+M.bz*b*z+M.cd*c*d+M.cz*c*z+M.dz*d*z)

/-- Initial state before any rows have been read. -/
def emptyBlock : Block := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩

/-- A block with only a terminal scalar coefficient. -/
def scalarBlock (t : ℤ) : Block := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,t⟩

/-- Integer outer product of a pivot strip. -/
def Strip.square (R : Strip) : Block :=
  ⟨R.a*R.a,R.a*R.b,R.a*R.c,R.a*R.d,R.a*R.z,
    R.b*R.b,R.b*R.c,R.b*R.d,R.b*R.z,
    R.c*R.c,R.c*R.d,R.c*R.z,
    R.d*R.d,R.d*R.z,
    R.z*R.z⟩

/-- The empty block carries zero energy for any input. -/
theorem empty_value (a b c d z : ℝ) : emptyBlock.value a b c d z = 0 := by
  simp [emptyBlock,Block.value]

/-- On the terminal block only the auxiliary square remains. -/
theorem scalar_value (t : ℤ) (a b c d z : ℝ) :
    (scalarBlock t).value a b c d z = t*z^2 := by
  simp [scalarBlock,Block.value]

/-- The rank-one update is an exact square. -/
theorem Strip.square_value (R : Strip) (a b c d z : ℝ) :
    R.square.value a b c d z = R.value a b c d z ^ 2 := by
  simp only [Strip.square,Block.value,Strip.value,Int.cast_mul]
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest
