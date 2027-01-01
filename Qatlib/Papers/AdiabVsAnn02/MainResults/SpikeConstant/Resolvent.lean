/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A shifted-generator bound with the linear mode removed

Using one binomial Poincaré inequality after taking a forward
difference controls the inverse of L−1 off its kernel. The proof
does not need a formula for any higher eigenvector.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant

open Coherent QuantumSpike Finset

/-- Differentiating in the weight lowers the number of bits by one. -/
theorem commute (n : ℕ) (p : ℝ) (f : ℕ → ℝ) (w : ℕ) :
    diff (generator (n+1) p f) w = diff f w + generator n p (diff f) w := by
  cases w <;> simp only [diff,generator,Nat.cast_zero,Nat.cast_succ,Nat.add_sub_cancel,
    Nat.zero_sub] <;> ring

private theorem twice (n : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    average (n+1) p (fun w => generator (n+1) p f w ^ 2) =
      variance (n+1) p *
        (average n p (fun w => diff f w ^ 2) + form n p (diff f)) := by
  simp only [sq]
  rw [green,Nat.add_sub_cancel,← generator_form]
  simp only [commute,average,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

private theorem expand (n : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    average n p (fun w => (generator n p f w - f w)^2) =
      average n p (fun w => generator n p f w ^ 2) - 2 * form n p f +
        average n p (fun w => f w ^ 2) := by
  rw [← generator_form]
  simp only [average,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- Weighted estimate of the norm in terms of the shifted generator
and the projection on its unique linear null mode. -/
theorem shifted {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) (f : ℕ → ℝ) :
    variance n p * (average n p (fun w => f w ^ 2) -
      average n p (fun w => (generator n p f w - f w)^2)) ≤
      average n p (fun w => f w * (w - n*p)) ^ 2 := by
  rw [first_mode,expand]
  cases n with
  | zero => simp [variance]
  | succ n =>
    rw [twice,Nat.add_sub_cancel]
    have he : form (n+1) p f =
        variance (n+1) p * average n p (fun w => diff f w ^ 2) := by
      rw [form,Nat.add_sub_cancel]
      rfl
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left (poincare hp n (diff f)) (sq_nonneg (variance (n+1) p))]

end Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant
