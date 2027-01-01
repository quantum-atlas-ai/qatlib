/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.ImperfectTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A nonzero neighboring matrix entry on any nontrivial torus

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
We examine the reverse preparation proposed in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Transfer

open Finset Filter Resolvent Matrix
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n]

omit [NeZero n] in
/-- A unit step along a coordinate reaches a different vertex when
the side length is greater than one. -/
theorem step_distinct (hn : 1 < n) (w : V n d) (j : Fin d) :
    w + step n j ≠ w := by
  have hu : (1:ZMod n) ≠ 0 := by
    have hx := ZMod.val_natCast_of_lt (show 1 < n from hn)
    rw [Nat.cast_one] at hx
    intro he
    simp [he] at hx
  intro he
  have hz := add_left_cancel (he.trans (add_zero w).symm)
  have hh := congrFun hz j
  simp [step,hu] at hh

/-- A neighboring coordinate of the kinetic image has modulus at
least one. The argument includes parallel orientations at n=2. -/
theorem neighbor_entry (hn : 1 < n) (w : V n d) (j : Fin d) :
    1 ≤ ‖(periodicLap n d *ᵥ Ket w) (w+step n j)‖ := by
  let x := w+step n j
  have hx : x ≠ w := step_distinct hn w j
  let f := fun i : Fin d =>
    (if x+step n i = w then (1:ℝ) else 0) + (if x-step n i = w then (1:ℝ) else 0)
  have hp (i : Fin d) : 0 ≤ f i := by unfold f;split_ifs <;> norm_num
  have hh : 1 ≤ f j := by
    have he : x-step n j = w := add_sub_cancel_right _ _
    unfold f
    rw [ite_eq_left he]
    split <;> norm_num
  have hu := hh.trans (single_le_sum (f:=f) (fun i _ => hp i) (mem_univ j))
  have he : (periodicLap n d *ᵥ Ket w) x = -((∑ i, f i:ℝ):ℂ) := by
    rw [periodicLap_apply,Complex.ofReal_sum,← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Qatlib.Foundations.PureStateMath.Ket,ite_eq_right hx,f,
      Complex.ofReal_add,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero]
    ring
  change 1 ≤ ‖(periodicLap n d *ᵥ Ket w) x‖
  rw [he,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans hu)]
  exact hu

/-- Pointwise bound for the local kinetic operator with the full
nearest-neighbor stencil. -/
theorem stencil_bound (v : QState (V n d)) {r : ℝ} (h : ∀ x, ‖v x‖ ≤ r)
    (x : V n d) : ‖(periodicLap n d *ᵥ v) x‖ ≤ 4*d*r := by
  rw [periodicLap_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin d, 4*r := by
      refine sum_le_sum fun i _ => ?_
      refine (norm_sub_le _ _).trans (le_trans
        (add_le_add (norm_sub_le _ _) (h (x-step n i))) ?_)
      rw [norm_mul,Complex.norm_ofNat]
      linarith [h x,h (x+step n i)]
    _ = _ := by simp;ring

end Qatlib.Papers.SpatialSearch03.MainResults.Transfer
