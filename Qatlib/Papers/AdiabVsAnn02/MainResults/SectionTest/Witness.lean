/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Integer witnesses for a single upper bound on the gap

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

/-- The padded empty vector is identically zero. -/
theorem data_empty : data [] = 0 := by
  funext i
  simp [data,NumberData.read]

/-- Every integer score vanishes on the zero vector. -/
theorem test_zero (P : Digits) (E : ℤ) (m : ℕ) : P.test E m 0 = 0 := by
  apply Int.cast_injective (α := ℝ)
  rw [Digits.test_eq]
  simp [Digits.score,Digits.left,Digits.right,embed]

/-- At level zero a single inequality suffices for the two-column test. -/
theorem spare (h : P.test E m (data v) ≤ 0) : P.pairTest E m v [] := by
  simp [Digits.pairTest,data_empty,test_zero,safe,h]

/-- Adding thresholds in the integer normalization exactly adds their
real values at the fixed denominator. -/
theorem real_add (A B : ℤ) : real (A+B) = real A+real B := by
  rw [real,Int.cast_add,add_div]
  rfl

/-- A comparison at one detuning uses a two-column test for the second
level and an unrestricted lower certificate for the ground level. -/
def Witness (A J : ℤ) (m : ℕ) (L U : Digits) (E : ℤ) (v w : List ℤ) : Prop :=
  L.lower A ∧ U.upper A ∧ Pair true (m+2) v w ∧
    U.pairTest (E+J) (m+2) v w ∧ lowerCheck L E m false [] = true

instance (A J : ℤ) (m : ℕ) (L U : Digits) (E : ℤ) (v w : List ℤ) :
    Decidable (Witness A J m L U E v w) := by unfold Witness;infer_instance

/-- The exact diagonal and Gram checks give an upper bound on the
separation at the specified value, independent of any interpolation. -/
theorem Witness.upper (h : Witness A J m P Q E v w) :
    separation (real A) ≤ real J := by
  obtain ⟨ha,hb,hp,hq,ht⟩ := h
  have hl := level_lower ha ht
  have hu := Digits.ceiling hb hp hq
  rw [real_add] at hu
  unfold separation
  linarith only [hl,hu]

end Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest
