/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The signed Schur update and its nonnegative remainder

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

/-- Fraction-free numerator before exact division by the preceding pivot. -/
def Frame.numerator (V : Frame) := (V.rest.scale V.pivot).sub V.strip.square

/-- Proposed next state, using the current pivot as its denominator. -/
def Frame.next (V : Frame) (D : ℤ) : Block := V.numerator.divide D

/-- Check all fifteen exact divisions by multiplication, with no
assumption on the sign of the preceding pivot. -/
def Frame.exactStep (V : Frame) (D : ℤ) : Bool :=
  ((V.next D).scale D).same V.numerator

/-- Fraction-free elimination with the squared residual kept explicit. -/
theorem Frame.identity {V : Frame} (he : V.exactStep D = true) (x a b c d z : ℝ) :
    (V.pivot:ℝ)*V.value x a b c d z =
      (V.pivot*x+V.strip.value a b c d z)^2+D*(V.next D).value a b c d z := by
  have hm : (D:ℝ)*(V.next D).value a b c d z = V.numerator.value a b c d z :=
    Block.division he _ _ _ _ _
  rw [hm,numerator,Block.sub_value,Block.scale_value,Strip.square_value,value]
  ring

/-- For a positive pivot the rescaled square is nonnegative. -/
theorem Frame.schur {V : Frame} (he : V.exactStep D = true)
    (hd : D ≠ 0) (hp : V.pivot ≠ 0) (x a b c d z : ℝ) :
    V.value x a b c d z/D =
      (V.pivot*x+V.strip.value a b c d z)^2/((V.pivot:ℝ)*D)+
        (V.next D).value a b c d z/V.pivot := by
  have hu : (D:ℝ) ≠ 0 := by exact_mod_cast hd
  have hv : (V.pivot:ℝ) ≠ 0 := by exact_mod_cast hp
  field_simp
  linarith only [Frame.identity he x a b c d z]

/-- A nonzero border admits a value of the auxiliary coordinate that
annuls the square of a negative pivot. -/
theorem Frame.cancel {V : Frame} (hz : V.strip.z ≠ 0) (x a b c d : ℝ) :
    ∃ z, V.pivot*x+V.strip.value a b c d z = 0 := by
  have ht : (V.strip.z:ℝ) ≠ 0 := by exact_mod_cast hz
  refine ⟨-(V.pivot*x+V.strip.value a b c d 0)/V.strip.z,?_⟩
  simp only [Strip.value,mul_zero,add_zero]
  field_simp
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest
