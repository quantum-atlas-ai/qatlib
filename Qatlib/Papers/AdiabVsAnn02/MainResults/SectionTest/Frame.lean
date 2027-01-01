/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Appending a pair of residual squares to the symmetric band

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

/-- One diagonal and two residuals with offsets zero, one and two.
The border belongs to a linear functional on the occupation inputs. -/
structure Term where
  /-- Harmonic diagonal less the energy threshold. -/
  main : ℤ
  /-- Coefficient of the chosen auxiliary constraint. -/
  border : ℤ
  /-- Weight on the first residual. -/
  linear : ℤ
  /-- Weight on the second residual. -/
  quadratic : ℤ
  /-- Coefficient at offset minus one. -/
  left : ℤ
  /-- Central coefficient of the first residual. -/
  middle : ℤ
  /-- Coefficient at offset one. -/
  right : ℤ
  /-- Coefficient at offset minus two. -/
  farLeft : ℤ
  /-- Central coefficient of the second residual. -/
  center : ℤ
  /-- Coefficient at offset two. -/
  farRight : ℤ

/-- A six-variable form split into a pivot, a linear coupling and
a trailing square block. -/
structure Frame where
  /-- Pivot numerator. -/
  pivot : ℤ
  /-- Remaining entries in that row. -/
  strip : Strip
  /-- Principal submatrix with the pivot index removed. -/
  rest : Block

/-- Real value of one row before its addition to the running state. -/
def Term.value (R : Term) (x a b c d z : ℝ) :=
  R.main*b^2+2*R.border*b*z+
    R.linear*(R.left*a+R.middle*b+R.right*c)^2+
    R.quadratic*(R.farLeft*x+R.center*b+R.farRight*d)^2

/-- Real evaluation in the six-variable window. -/
def Frame.value (V : Frame) (x a b c d z : ℝ) :=
  V.pivot*x^2+2*x*V.strip.value a b c d z+V.rest.value a b c d z

/-- Insert one row while retaining the common denominator D. The
new mode d can enter only through the quadratic residual. -/
def Term.insert (R : Term) (D : ℤ) (M : Block) : Frame :=
  let u := D*R.linear
  let v := D*R.quadratic
  ⟨M.aa+v*R.farLeft^2,
    ⟨M.ab,M.ac+v*R.farLeft*R.center,M.ad,v*R.farLeft*R.farRight,M.az⟩,
    ⟨M.bb+u*R.left^2,M.bc+u*R.left*R.middle,M.bd+u*R.left*R.right,0,M.bz,
      M.cc+D*R.main+u*R.middle^2+v*R.center^2,M.cd+u*R.middle*R.right,
      v*R.center*R.farRight,M.cz+D*R.border,M.dd+u*R.right^2,0,M.dz,
      v*R.farRight^2,0,M.zz⟩⟩

/-- The integer update adds precisely the new residuals and the
corresponding diagonal and border terms. -/
theorem Term.insert_value (R : Term) (D : ℤ) (M : Block) (x a b c d z : ℝ) :
    (R.insert D M).value x a b c d z =
      M.value x a b c z+D*R.value x a b c d z := by
  simp only [insert,value,Frame.value,Strip.value,Block.value,Int.cast_add,
    Int.cast_mul,Int.cast_zero,Int.cast_pow]
  ring

/-- A zero leading coordinate can simply be dropped. -/
theorem Frame.skip (V : Frame) (a b c d z : ℝ) :
    V.value 0 a b c d z = V.rest.value a b c d z := by simp [value]

end Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest
