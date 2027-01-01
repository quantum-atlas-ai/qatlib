/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Character
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Orthogonality from a one-step translation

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


theorem wave_neg (m x : V n d) : wave m (-x) = conj (wave m x) := by
  simp only [wave,Pi.neg_apply,mul_neg,sum_neg_distrib,ZMod.stdAddChar_apply,
    AddChar.map_neg_eq_inv]
  exact Circle.coe_inv_eq_conj _

theorem wave_sub (m x y : V n d) : wave m (x-y) = wave m x * conj (wave m y) := by
  rw [sub_eq_add_neg,wave_add,wave_neg]

theorem wave_sum (m : V n d) :
    ∑ x, wave m x = if m = 0 then ((n^d : ℕ) : ℂ) else 0 := by
  split
  · next h => simp [h]
  · next h =>
      obtain ⟨i,hi⟩ : ∃ j, m j ≠ 0 := by
        by_contra! h'
        exact h (funext h')
      have hu : wave m (step n i) ≠ 1 := by
        rw [wave_step,← (ZMod.stdAddChar (N := n)).map_zero_eq_one]
        exact ZMod.injective_stdAddChar.ne hi
      have ht : (∑ x, wave m x) * wave m (step n i) = ∑ x, wave m x := by
        simp_rw [sum_mul,← wave_add]
        exact Equiv.sum_comp (Equiv.addRight (step n i)) (wave m)
      exact (mul_eq_zero.mp (show (∑ x, wave m x) * (wave m (step n i) - 1) = 0 by
        rw [mul_sub,ht,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr hu)

theorem wave_orthogonal (x y : V n d) :
    ∑ m, wave m x * conj (wave m y) = if x = y then ((n^d : ℕ) : ℂ) else 0 := by
  simp_rw [← wave_sub, fun m => wave_comm m (x-y)]
  simp only [wave_sum,sub_eq_zero]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
