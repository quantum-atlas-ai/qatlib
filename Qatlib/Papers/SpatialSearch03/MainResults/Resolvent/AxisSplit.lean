/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.AxisPulse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Propagating the residual amplitude across all lines of one axis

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


variable (i : Fin d) (z : V n d) (f : QState (V n d)) {k : ℕ}

def axisState (k : ℕ) : QState (V n d) :=
  fun x => (pulse n k (relativeSite i z x) : ℂ) * f x

omit [NeZero n] in
theorem index_distinct (hk : k+1 < n) : (k:ZMod n) ≠ ((k+1:ℕ):ZMod n) := by
  intro he
  have hh := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (by omega : k < n),ZMod.val_natCast_of_lt hk] at hh
  omega

def splitLayer (hk : k+1 < n) :=
  exchange i z (k:ZMod n) ((k+1:ℕ):ZMod n) (by push_cast;rfl) (index_distinct hk)
    _ _ (pulse_parameters hk)

theorem split_transition (hk : k+1 < n) (hf : ∀ x, f (x + step n i) = f x) :
    (splitLayer i z hk).gate *ᵥ axisState i z f k = axisState i z f (k+1) := by
  have hu : k < n := by omega
  have h0 := residual_pos hu
  have hz : (residualSize n k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have h1 : (k:ZMod n) + 1 = ((k+1:ℕ):ZMod n) := by push_cast;rfl
  have h2 : ((k+1:ℕ):ZMod n) - 1 = (k:ZMod n) := by rw [← h1,add_sub_cancel_right]
  funext x
  rw [splitLayer,exchange_action]
  by_cases ha : relativeSite i z x = (k:ZMod n)
  · rw [ite_eq_left ha,axisState,axisState,axisState,relative_add,ha,h1,
      pulse_start_value hu,pulse_next_empty hk,pulse_left_value hu]
    push_cast
    simp only [mul_zero,zero_mul,add_zero]
    field_simp
  by_cases hb : relativeSite i z x = ((k+1:ℕ):ZMod n)
  · have he : f (x - step n i) = f x := by
      have h := hf (x - step n i)
      rwa [sub_add_cancel,eq_comm] at h
    rw [ite_eq_right ha,ite_eq_left hb,axisState,axisState,axisState,relative_sub,hb,h2,
      pulse_next_empty hk,pulse_start_value hu,pulse_start_value hk,he]
    push_cast
    simp only [mul_zero,zero_mul,zero_add,neg_zero]
    field_simp
  rw [ite_eq_right ha,ite_eq_right hb,axisState,axisState,pulse_other hk ha hb]

theorem axis_initial (x : V n d) :
    axisState i z f 0 x = if x i = z i then f x else 0 := by
  rw [axisState,pulse_zero,relativeSite]
  by_cases he : x i = z i
  · simp [he]
  · simp [he,sub_eq_zero]

theorem axis_final (x : V n d) :
    axisState i z f (n-1) x = (flatEntry n : ℂ) * f x := by
  rw [axisState,pulse_final]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
