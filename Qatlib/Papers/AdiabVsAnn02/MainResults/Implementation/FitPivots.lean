/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitSweep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From the checked absolute sizes to signed real pivots

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Coherent Tunneling
variable {n m i j k q : ℕ} {a b c d s t x y z u v r p h l g ε δ : ℝ}

namespace TripleFit

namespace Test

private theorem signed_diff (x y : ℕ) (b : Bool)
    (h : 0 < if b then y-x else x-y) :
    (if b then (-1:ℝ) else 1)*((if b then y-x else x-y : ℕ):ℝ) = (x:ℝ)-y := by
  cases b
  · simp only [Bool.false_eq_true,ite_false,one_mul] at h ⊢
    exact Nat.cast_sub (by omega)
  simp only [ite_true,neg_one_mul] at h ⊢
  rw [Nat.cast_sub (by omega : x ≤ y)]
  ring

private theorem parts (x : ℤ) :
    (x.toNat:ℝ)-(-x).toNat = x := by exact_mod_cast Int.toNat_sub_toNat_neg x

variable (T : Test q n)

/-- One successful natural-number update exactly realizes a signed
minor recurrence, without rounding or a division test. -/
theorem signed_step (h : T.check = true) (hi : i ≤ n) :
    T.direction i*((T.steps (i+1)).value:ℝ) =
      (T.diag i:ℝ)*(T.steps i).value-
        T.direction (i-1)*T.link i*(T.steps i).previous := by
  have he := T.value_pos h (Nat.succ_le_succ hi)
  rw [steps,update] at he ⊢
  dsimp only at he ⊢
  unfold direction
  rw [signed_diff _ _ _ he]
  cases hb : T.negative (i-1) <;> simp only [Bool.false_eq_true,ite_false,ite_true,Nat.cast_add,
    Nat.cast_mul,Nat.cast_zero] <;>
    linear_combination ((T.steps i).value:ℝ)*parts (T.diag i)

/-- Signed pivot with a positive denominator. -/
theorem pivot_sign (h : T.check = true) (i : Fin (n+1)) :
    if T.negative i then T.pivot i < 0 else 0 < T.pivot i := by
  have hp : 0 < ((T.steps (i.val+1)).value:ℝ) :=
    Nat.cast_pos.mpr (T.value_pos h i.isLt)
  have hd : 0 < ((T.steps i.val).value:ℝ) :=
    Nat.cast_pos.mpr (T.value_pos h i.isLt.le)
  unfold pivot direction
  split
  · exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hp) hd
  exact div_pos (mul_pos zero_lt_one hp) hd

/-- All pivots used in elimination are nonzero. -/
theorem pivot_ne (h : T.check = true) (i : Fin (n+1)) : T.pivot i ≠ 0 := by
  have he := T.pivot_sign h i
  split at he
  · exact he.ne
  exact he.ne'

/-- The first pivot is the shifted boundary diagonal. -/
theorem pivot_zero (h : T.check = true) : T.pivot 0 = (T.diag 0:ℝ) := by
  have he := T.signed_step h (Nat.zero_le n)
  change T.direction 0*((T.steps 1).value:ℝ)/((T.steps 0).value:ℝ) = _
  rw [he]
  simp [steps]

/-- The next pivot is the diagonal minus the edge square divided by
the previous pivot. -/
theorem pivot_step (h : T.check = true) (i : Fin n) :
    T.pivot i.succ = (T.diag (i.val+1):ℝ)-T.link (i.val+1)/T.pivot i.castSucc := by
  have hp : ((T.steps i.val).value:ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (T.value_pos h (by omega : i.val ≤ n+1))).ne'
  have hd : ((T.steps (i.val+1)).value:ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (T.value_pos h (by omega : i.val+1 ≤ n+1))).ne'
  have he : (T.steps (i.val+1)).previous = (T.steps i.val).value := rfl
  simp only [pivot,Fin.val_succ,Fin.val_castSucc]
  rw [T.signed_step (i := i.val+1) h i.isLt,Nat.add_sub_cancel,he]
  unfold direction
  split <;> field_simp

end Test

end TripleFit

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
