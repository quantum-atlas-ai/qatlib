/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Six.Action
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two exact matrices solve the original six-position problem
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Six

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Foundations.PureStateMath
open scoped Matrix

variable {n k j : ℕ}



theorem oracle_sign (t : Fin 6) (i : Z) : Fsign 6 t.val i = sign (i-front t) := by
  have h : ∀ t : Fin 6, ∀ j : Z, (j-front t).val < 6 ↔
      (j.val < 6 ∧ ¬j.val < t.val ∨ ¬j.val < 6 ∧ j.val-6 < t.val) := by
    decide +kernel
  unfold Fsign fSign sign
  simp only [h]
  split_ifs <;> first | (exfalso; omega) | norm_num

theorem start (t : Fin 6) :
    ApplyGate (insertOracle 6 t) (Uniform Z) = state (sqrt 12)⁻¹ sign (front t) := by
  rw [insertOracle, oracleMatrix, applyGate_diagonal]
  ext i : 1
  rw [oracle_sign t i, state, Uniform, Fintype.card_fin]
  simp [mul_comm]

theorem intermediate (v : Vec) (t : Fin 6) :
    ApplyGate (gate (first v)) (ApplyGate (insertOracle 6 t) (Uniform Z)) =
      state (sqrt 2)⁻¹ (minus v) (front t) := by
  have he : sqrt 12 = sqrt 2 * sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  rw [start, translated]
  ext i : 1
  rw [state, first_action, state, he]
  congr 1
  field_simp

theorem queried (v : Vec) (t : Fin 6) :
    ApplyGate (insertOracle 6 t) (state (sqrt 2)⁻¹ (minus v) (front t)) =
      state (sqrt 2)⁻¹ (plus v) (front t) := by
  rw [insertOracle, oracleMatrix, applyGate_diagonal]
  ext i : 1
  rw [oracle_sign t i, state, state, sign, minus, plus]
  split <;> simp

/-- The same two real circulant gates work at every insertion position.
The two surviving coordinates are exactly t and t+6. -/
theorem output (v : Vec) (hv : Valid v) (t : Fin 6) :
    ApplyGate (gate (second v)) (ApplyGate (insertOracle 6 t)
      (ApplyGate (gate (first v)) (ApplyGate (insertOracle 6 t) (Uniform Z)))) =
      state (sqrt 2)⁻¹ (impulse 1) (front t) := by
  rw [intermediate, queried, translated, funext (second_action v hv)]

theorem paired_target (t : Fin 6) :
    state (sqrt 2)⁻¹ (impulse 1) (front t) =
    fun i => (sqrt 2 : ℂ)⁻¹ * (Ket (front t) i + Ket (front t + 6) i) := by
  ext i : 1
  have h : i-front t = 6 ↔ i = front t+6 := by rw [sub_eq_iff_eq_add, add_comm]
  simp only [state, impulse, h, sub_eq_zero, Ket]
  split_ifs <;> simp

end Qatlib.Papers.OrderedInsert99.MainResults.Six
