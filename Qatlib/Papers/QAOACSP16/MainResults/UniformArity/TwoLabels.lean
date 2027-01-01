/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two simultaneous active derivatives

When both observed derivatives are nonzero, each is plus or minus
one half and has the same sign as its deviation from the mean.
Opposite derivatives force a full unit after subtracting the two
deleted-label terms. All other samples give a nonnegative quantity.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Arity

open PredicateFour.CSPFamily PredicateFour.CSPModel Greedy

private theorem scalar {u v x y : ℝ} (b : Bool)
    (hu : u = -1/2 ∨ u = 0 ∨ u = 1/2) (hv : v = -1/2 ∨ v = 0 ∨ v = 1/2)
    (hx : -1/2 < x ∧ x < 1/2) (hy : -1/2 < y ∧ y < 1/2)
    (hp : 0 ≤ u*(u-x)) (hq : 0 ≤ v*(v-y)) :
    8*(u^2*v^2) - 2*(u*v) ≤
      (u+v)*Smooth.sign b ((u-x)+(v-y)) -
        Smooth.sign b (v-y)*u - Smooth.sign b (u-x)*v := by
  have h₁ := Smooth.aligned b hp (v-y)
  have h₂ := Smooth.aligned b hq (u-x)
  rw [add_comm (v-y)] at h₂
  have hn : 0 ≤ (u+v)*Smooth.sign b ((u-x)+(v-y)) -
      Smooth.sign b (v-y)*u - Smooth.sign b (u-x)*v := by linarith only [h₁,h₂]
  have neg {t : ℝ} (h : t < 0) : Smooth.sign b t = -1 := by
    simp [Smooth.sign,Centered.choose,h,not_lt.mpr h.le]
  have pos {t : ℝ} (h : 0 < t) : Smooth.sign b t = 1 := by
    simp [Smooth.sign,Centered.choose,h]
  rcases hu with h|h|h <;> rcases hv with g|g|g <;>
    try (refine le_trans ?_ hn; rw [h,g];norm_num;done)
  · rw [h,g,neg (by linarith : -1/2-x < 0),pos (by linarith : 0 < 1/2-y)]
    norm_num
  · rw [h,g,pos (by linarith : 0 < 1/2-x),neg (by linarith : -1/2-y < 0)]
    norm_num

variable {V : Type} [Fintype V] [DecidableEq V] (Q R : Predicate V) (j : V)
variable (hq : ∀ x, Q.val x = 0 ∨ Q.val x = 1) (hr : ∀ x, R.val x = 0 ∨ R.val x = 1)
variable (hj : j ∈ Q.scope) (hj' : j ∈ R.scope)
variable (h₂ : 2 ≤ Q.scope.card) (h₂' : 2 ≤ R.scope.card)
variable (ht : Walsh.coeff Q.val Q.scope ≠ 0) (ht' : Walsh.coeff R.val R.scope ≠ 0)
include hq hr hj hj' h₂ h₂' ht ht'

/-- A pointwise two-label bound on the printed response. -/
theorem pair_score (x : V → Bool) (b : Bool) :
    let u := Greedy.slope Q j x
    let v := Greedy.slope R j x
    let z := MeanRule.deviation Q j x
    let w := MeanRule.deviation R j x
    8*(u^2*v^2) - 2*(u*v) ≤
      (u+v)*Smooth.sign b (z+w) - Smooth.sign b w*u - Smooth.sign b z*v :=
  scalar b (MeanRule.values Q j hq x) (MeanRule.values R j hr x)
    (MeanRule.strict Q j hq hj h₂ ht) (MeanRule.strict R j hr hj' h₂' ht')
    (MeanRule.aligned Q j hq x) (MeanRule.aligned R j hr x)

end Qatlib.Papers.QAOACSP16.MainResults.Arity
