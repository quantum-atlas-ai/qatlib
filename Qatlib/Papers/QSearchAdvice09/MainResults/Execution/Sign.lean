/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sharp control of the change at one address

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset
namespace Progress
variable {I : Type}

/-- The squared norm of a sum is controlled by the number of terms. -/
theorem size (s : Finset I) (z : I → ℂ) :
    ‖∑ i ∈ s, z i‖^2 ≤ (s.card:ℝ) * ∑ i ∈ s, ‖z i‖^2 := by
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖z i‖)

private theorem product {a b v t : ℝ} (ha : 0 ≤ a)
    (hv : 0 ≤ v) (ht : 0 ≤ t) (h : b^2 ≤ t^2*v) :
    2*a*b ≤ t*(a^2+v) := by
  have hs := Real.sq_sqrt hv
  have he : b ≤ t*Real.sqrt v := by
    have h2 : b^2 ≤ (t*Real.sqrt v)^2 := by rw [mul_pow,hs];exact h
    nlinarith only [h2,mul_nonneg ht (Real.sqrt_nonneg v)]
  calc
    _ ≤ 2*a*(t*Real.sqrt v) := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ _ := by
      have hl : 2*a*Real.sqrt v ≤ a^2+v := by nlinarith only [hs,sq_nonneg (a-Real.sqrt v)]
      linarith only [mul_le_mul_of_nonneg_left hl ht]

private theorem flip_bound (a b : ℂ) :
    ‖a+b‖^2 ≤ ‖-a+b‖^2+4*‖a‖*‖b‖ := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le b a) 2
  rw [sq_abs,show b-a = -a+b from sub_eq_neg_add b a] at h₁
  nlinarith only [h,h₁]

/-- At a fixed response coordinate a singleton phase oracle flips at
most one of the candidate inputs. Their total mass pays for the loss
of coherence, even when the input vectors are subnormalized. -/
theorem one_sign [DecidableEq I] (s : Finset I) (z : I → ℂ) (x : I) :
    ‖∑ i ∈ s, z i‖^2 ≤ ‖∑ i ∈ s, if i=x then -z i else z i‖^2 +
      2 * Real.sqrt (s.card-1:ℕ) * ∑ i ∈ s, ‖z i‖^2 := by
  by_cases hx : x ∈ s
  · let B := ∑ i ∈ s.erase x, z i
    have he : (∑ i ∈ s.erase x, if i=x then -z i else z i) = B := by
      exact sum_congr rfl (fun i hi => ite_eq_right (ne_of_mem_erase hi))
    have h := size (s.erase x) z
    rw [card_erase_of_mem hx] at h
    have hb : ‖B‖^2 ≤ (Real.sqrt (s.card-1:ℕ))^2 * ∑ i ∈ s.erase x, ‖z i‖^2 := by
      rw [Real.sq_sqrt (by positivity)]
      exact h
    have hp := product (norm_nonneg (z x))
      (sum_nonneg fun _ _ => sq_nonneg _) (Real.sqrt_nonneg _) hb
    rw [← add_sum_erase s _ hx,← add_sum_erase s (fun i => if i=x then -z i else z i) hx,
        ← add_sum_erase s (fun i => ‖z i‖^2) hx,he,ite_eq_left (Eq.refl x)]
    change ‖z x+B‖^2 ≤ ‖-z x+B‖^2 + _
    linarith only [hp,flip_bound (z x) B]
  have he : (∑ i ∈ s, if i=x then -z i else z i) = ∑ i ∈ s, z i :=
    sum_congr rfl (fun i hi => ite_eq_right (fun e : i=x => hx (e ▸ hi)))
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

end Progress

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
