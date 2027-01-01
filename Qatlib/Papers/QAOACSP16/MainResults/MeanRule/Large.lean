/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.MeanRule.GroupMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The original rule at high-degree sites

Averaging the affine inequality uses only the sum of the cross
moments. The constant for such sites is exactly 2⁻⁽²¹ᵏ⁺¹³⁾ and
holds separately for every fallback vector.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.MeanRule

open PredicateFour.CSPFamily PredicateFour.Typicality Greedy Dependence

/-- Natural scale above which the smoothing estimate applies. -/
def threshold (k : ℕ) := Smooth.cutoff (fraction k ^ 2)

/-- Gain coefficient on a high-degree site. -/
def rate (k : ℕ) := Smooth.margin (fraction k ^ 2) * fraction k

/-- Positivity of the cutoff. -/
theorem threshold_pos (k : ℕ) : 0 < threshold k :=
  Smooth.cutoff_pos (pow_pos (range k).1 2)

/-- Positivity of the high-degree rate. -/
theorem rate_pos (k : ℕ) : 0 < rate k :=
  mul_pos (Smooth.margin_pos (pow_pos (range k).1 2)) (range k).1

/-- The rate is single exponential in the arity bound. -/
theorem rate_eq (k : ℕ) : rate k = 1/(2:ℝ)^(21*k+13) := by
  rw [rate,Smooth.margin,fraction,pow_add,Nat.mul_comm 21 k,pow_mul,
    show (8:ℝ)^k = ((2:ℝ)^k)^3 by rw [pow_right_comm];norm_num]
  ring

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable (F : CSPFamily V P) (j : V) (b : V → Bool) {k : ℕ}
variable (ht : F.Typical)
variable (hb : ∀ i p x, (F.pred i p).val x = 0 ∨ (F.pred i p).val x = 1)
include ht hb

/-- An average at a single site can never lower the score. -/
theorem nonnegative : 0 ≤ gain F j b := by
  have hz (f : (V → Bool) → ℝ) (h : ∀ x, 0 ≤ f x) : 0 ≤ uniformCube.expect f :=
    (Avg.constant uniformCube _).ge.trans (Avg.mono _ h)
  exact hz _ fun r => hz _ fun x => response_nonnegative F j r x b ht hb

/-- Affine comparison integrated over both uniform draws. -/
theorem integrated (h : threshold k ≤ Real.sqrt (atVertex F.scope j).card) :
    Smooth.margin (fraction k ^ 2) * Real.sqrt (atVertex F.scope j).card *
      (mass F j - fraction k * (atVertex F.scope j).card) ≤
      (atVertex F.scope j).card * gain F j b := by
  have hs (r : V → Bool) : ((active F.scope r j).card:ℝ) ≤
      Real.sqrt (atVertex F.scope j).card ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    exact Nat.cast_le.mpr (active_le F.scope r j)
  have he := Avg.mono uniformCube fun r => Avg.mono uniformCube fun x =>
    response_affine F j r x b ht hb (hs r) (range k).1 (range k).2 h
  simp only [Real.sq_sqrt (Nat.cast_nonneg _),Avg.mul,Avg.sub,Avg.constant] at he
  exact he

/-- Expected contribution of a single high-degree site. No structural
restriction on intersections or triangles among clauses is needed. -/
theorem large (hw : F.BoundedArity k) (h₂ : ∀ i, 2 ≤ (F.scope i).card)
    (htop : ∀ i p, Walsh.coeff (F.pred i p).val (F.scope i) ≠ 0)
    (h : threshold k ≤ Real.sqrt (atVertex F.scope j).card) :
    rate k * Real.sqrt (atVertex F.scope j).card ≤ gain F j b := by
  have hp := (threshold_pos k).trans_le h
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mp hp)
  refine le_trans ?_ (integrated F j b ht hb h)
  have he := mul_le_mul_of_nonneg_left (mass_floor F j hb hw h₂ htop)
    (mul_pos (Smooth.margin_pos (pow_pos (range k).1 2)) hp).le
  rw [rate]
  linarith only [he]

end Qatlib.Papers.QAOACSP16.MainResults.MeanRule
