/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.LocalExchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# An exact nearest-neighbor splitting schedule for a periodic line

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]

open Real

variable {k : ℕ}

def flatEntry (n : ℕ) := (Real.sqrt (n:ℝ))⁻¹

def residualSize (n k : ℕ) := Real.sqrt ((n:ℝ)-k)

/-- After k layers the first k sites have their final amplitudes.
The remaining mass is at site k. -/
def pulse (n k : ℕ) (j : ZMod n) : ℝ :=
  if j.val < k then flatEntry n
  else if j.val = k then residualSize n k * flatEntry n else 0

theorem pulse_zero (j : ZMod n) : pulse n 0 j = if j = 0 then 1 else 0 := by
  have hp := NeZero.pos n
  simp [pulse,residualSize,flatEntry,ZMod.val_eq_zero,Real.sqrt_pos.mpr
    (Nat.cast_pos.mpr hp : (0:ℝ)<n) |>.ne']

theorem pulse_final (j : ZMod n) : pulse n (n-1) j = flatEntry n := by
  have h := j.val_lt
  have he : residualSize n (n-1) = 1 := by
    rw [residualSize,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,sub_sub_cancel,Real.sqrt_one]
  rw [pulse,he,one_mul]
  split
  · rfl
  · rw [ite_eq_left (by omega)]

omit [NeZero n] in
theorem residual_pos (hk : k < n) : 0 < residualSize n k :=
  Real.sqrt_pos.mpr (sub_pos.mpr (Nat.cast_lt.mpr hk))

omit [NeZero n] in
theorem pulse_parameters (hk : k+1 < n) :
    (residualSize n k)⁻¹ ^ 2 + (residualSize n (k+1) / residualSize n k)^2 = 1 := by
  have hp := residual_pos (show k < n by omega)
  rw [div_pow,inv_pow]
  have he : residualSize n k ^ 2 = (n:ℝ) - k :=
    Real.sq_sqrt (sub_nonneg.mpr (Nat.cast_le.mpr (by omega : k ≤ n)))
  have hu : residualSize n (k+1) ^ 2 = (n:ℝ) - (k+1:ℕ) :=
    Real.sq_sqrt (sub_nonneg.mpr (Nat.cast_le.mpr hk.le))
  rw [← one_div,← add_div,div_eq_iff (sq_pos_of_pos hp).ne',hu,he]
  push_cast
  ring

theorem pulse_other {j : ZMod n} (hk : k+1 < n) (ha : j ≠ (k : ZMod n))
    (hb : j ≠ ((k+1:ℕ) : ZMod n)) : pulse n (k+1) j = pulse n k j := by
  have ha' : j.val ≠ k := by
    intro h
    apply ha
    exact ZMod.val_injective n (by rw [h,ZMod.val_natCast_of_lt (by omega : k < n)])
  have hb' : j.val ≠ k+1 := by
    intro h
    apply hb
    exact ZMod.val_injective n (by rw [h,ZMod.val_natCast_of_lt hk])
  unfold pulse
  split_ifs <;> first | rfl | omega

omit [NeZero n] in
theorem pulse_start_value (hk : k < n) :
    pulse n k (k:ZMod n) = residualSize n k * flatEntry n := by
  simp [pulse,ZMod.val_natCast_of_lt hk]

omit [NeZero n] in
theorem pulse_next_empty (hk : k+1 < n) : pulse n k ((k+1:ℕ) : ZMod n) = 0 := by
  rw [pulse,ZMod.val_natCast_of_lt hk,ite_eq_right (by omega),ite_eq_right (by omega)]

omit [NeZero n] in
theorem pulse_left_value (hk : k < n) : pulse n (k+1) (k:ZMod n) = flatEntry n := by
  rw [pulse,ZMod.val_natCast_of_lt hk,ite_eq_left (by omega)]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
