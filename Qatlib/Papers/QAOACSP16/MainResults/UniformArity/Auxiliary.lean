/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.MeanRule.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A root-degree upper bound at any auxiliary variable

For each fixed mask and assignment the raw derivative sum is a sum
of independent centered variables. Bounding its absolute moment
avoids any assumption about how the output sign is chosen.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Arity

open PredicateFour.CSPFamily PredicateFour.Typicality Greedy Dependence

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable (F : CSPFamily V P) (j : V) (b : V → Bool)
variable (ht : F.Typical) (hb : ∀ i t x, (F.pred i t).val x = 0 ∨ (F.pred i t).val x = 1)
include ht hb

/-- Upper bound before integrating over the random mask. -/
theorem marked_upper (r x : V → Bool) :
    MeanRule.response F j r x b ≤ Real.sqrt (atVertex F.scope j).card := by
  rw [MeanRule.score_eq]
  rcases (atVertex F.scope j).eq_empty_or_nonempty with he|he
  · have ha : active F.scope r j = ∅ := by simp [active,he]
    simp [Smooth.score,ha,subtotal,Avg.constant,he]
  have hp : 0 < Real.sqrt (atVertex F.scope j).card :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr he))
  have hs : ((active F.scope r j).card:ℝ) ≤ Real.sqrt (atVertex F.scope j).card ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (active_le F.scope r j)
  refine le_trans ?_ (Smooth.abs_upper (fun _ => F.law) (gradient F j x)
    (active F.scope r j) (MeanRule.gradient_zero F j x ht)
    (fun i t => (MeanRule.half _ _ (hb i t) x).trans (by norm_num)) hp hs)
  unfold Smooth.score Smooth.test
  refine Avg.mono _ fun ω => ?_
  exact (le_abs_self _).trans_eq (by rw [abs_mul,Smooth.abs_sign,mul_one])

/-- The same bound on the full contribution. -/
theorem upper : MeanRule.gain F j b ≤ Real.sqrt (atVertex F.scope j).card := by
  have he := Avg.mono (uniformCube (V := V)) fun r =>
    Avg.mono (uniformCube (V := V)) (marked_upper F j b ht hb r)
  simp only [Avg.constant] at he
  exact he

/-- A shared auxiliary site contributes at most its degree divided by √s
when it is used at least s times or is isolated. -/
theorem shared {s : ℕ} (hs : 0 < s)
    (hd : (atVertex F.scope j).card = 0 ∨ s ≤ (atVertex F.scope j).card) :
    MeanRule.gain F j b ≤ (atVertex F.scope j).card / Real.sqrt s := by
  refine (upper F j b ht hb).trans ?_
  rcases hd with h|h
  · simp [h]
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr h))
    (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (Nat.cast_nonneg _))

end Qatlib.Papers.QAOACSP16.MainResults.Arity
