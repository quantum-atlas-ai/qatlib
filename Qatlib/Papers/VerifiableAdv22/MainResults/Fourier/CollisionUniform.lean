/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.VerifiableAdv22.MainResults.Vocabulary
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Collision probability and distance from uniform

Lemma 7.5 of [Verifiable Quantum Advantage without Structure](https://arxiv.org/abs/2204.02063v3)
compares a finite distribution with the uniform distribution by subtracting the uniform
collision mass and applying a finite Cauchy–Schwarz bound.
-/

open Finset
open scoped BigOperators
open Qatlib.Papers.VerifiableAdv22.MainResults

namespace Qatlib.Papers.VerifiableAdv22.MainResults

variable {α : Type*} [Fintype α] [Nonempty α]

/-- The squared Euclidean deviation from uniform equals the excess collision probability. -/
theorem sum_sq_deviation_from_uniform (p : ProbDist α) :
    (∑ a, (p.prob a - (uniformProb α).prob a) ^ 2) =
      collisionProb p - (Fintype.card α : ℝ)⁻¹ := by
  let N : ℝ := Fintype.card α
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change (∑ a, (p.prob a - N⁻¹) ^ 2) = (∑ a, p.prob a ^ 2) - N⁻¹
  have hconst : N * (N⁻¹) ^ 2 = N⁻¹ := by
    field_simp
  simp only [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_sum, ← sum_mul, p.sum_one, one_mul, hconst]
  ring

/-- A collision budget of `(1 + ε) / |α|` implies total variation distance
at most `√ε / 2` from the uniform distribution. -/
theorem stat_dist_uniform_le_of_collision_prob (p : ProbDist α) {ε : ℝ}
    (hε : 0 ≤ ε) (hcol : collisionProb p ≤ (1 + ε) / Fintype.card α) :
    statDist p (uniformProb α) ≤ Real.sqrt ε / 2 := by
  let N : ℝ := Fintype.card α
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hN' : N ≠ 0 := hN.ne'
  have hbound : N * (collisionProb p - N⁻¹) ≤ ε := by
    have h := (le_div_iff₀ hN).mp hcol
    have hcancel : N * N⁻¹ = 1 := mul_inv_cancel₀ hN'
    rw [mul_sub, hcancel]
    linarith only [h]
  let f := fun a => |p.prob a - (uniformProb α).prob a|
  have hsq := sq_sum_le_card_mul_sum_sq (s := (univ : Finset α)) (f := f)
  change (∑ a, f a) ^ 2 ≤ ((univ : Finset α).card : ℝ) * ∑ a, f a ^ 2 at hsq
  simp only [f, sq_abs, card_univ, sum_sq_deviation_from_uniform] at hsq
  have hnorm : 0 ≤ ∑ a, f a := sum_nonneg fun a _ => abs_nonneg _
  have hsqrt := (sq_le_sq₀ hnorm (Real.sqrt_nonneg ε)).mp
    ((hsq.trans hbound).trans_eq (Real.sq_sqrt hε).symm)
  change (1 / 2 : ℝ) * (∑ a, f a) ≤ Real.sqrt ε / 2
  linarith only [hsqrt]

end Qatlib.Papers.VerifiableAdv22.MainResults
