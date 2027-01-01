/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Coherence after a terminal readout

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset
namespace Progress
variable {I : Type}

private theorem split_bound (a b : ℂ) {t : ℝ} (ht : 0<t) :
    ‖a+b‖^2 ≤ (1+t)*‖a‖^2 + ((1+t)/t)*‖b‖^2 := by
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2)
  field_simp
  linarith only [sq_nonneg (t*‖a‖-‖b‖)]

/-- A terminal report labels at most one member of the input family
correctly. The extra term involves only the mass of wrong reports. -/
theorem report [DecidableEq I] (s : Finset I) (z : I → ℂ) (x : I)
    {t : ℝ} (ht : 0<t) :
    ‖∑ i ∈ s, z i‖^2 ≤ (1+t)*(∑ i ∈ s, ‖z i‖^2) +
      ((1+t)/t)*s.card * (∑ i ∈ s, if x=i then 0 else ‖z i‖^2) := by
  let a i := if x=i then z i else 0
  let b i := if x=i then 0 else z i
  have he : (∑ i ∈ s,z i) = (∑ i ∈ s,a i) + ∑ i ∈ s,b i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by by_cases h : x=i <;> simp [a,b,h]
  have ha : ‖∑ i ∈ s,a i‖^2 ≤ ∑ i ∈ s,‖z i‖^2 := by
    by_cases h : x ∈ s
    · simpa [a,h] using
        (single_le_sum (f := fun i => ‖z i‖^2) (fun i _ => sq_nonneg _) h)
    · simpa [a,h] using (sum_nonneg (s := s) (fun i _ => sq_nonneg ‖z i‖))
  rw [he]
  apply le_trans (split_bound _ _ ht)
  apply add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (size s b).trans_eq ?_
  congr 1
  exact sum_congr rfl fun i _ => by by_cases h : x=i <;> simp [b,h]

end Progress

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
