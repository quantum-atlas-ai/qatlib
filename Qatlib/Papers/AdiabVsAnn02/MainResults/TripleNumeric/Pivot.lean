/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric.Sweep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Real pivots from the integer certificate

The real quotient at row i is well-defined by the verified nonzero
product of neighboring minors. Its recurrence will complete a square
at precisely the same row of the physical quadratic form.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric

namespace Cert

variable {n : ℕ} (C : Cert n)

/-- Pivot at the indicated weight in the scaled form. -/
def pivot (i : Fin (n+1)) := (C.minor (i.val+1) : ℝ) / C.minor i

private theorem product_ne (h : C.Accepted) (i : Fin (n+1)) :
    C.minor (i.val+1) * C.minor i.val ≠ 0 := by
  have he := C.sign h i
  split at he
  · exact he.ne
  · exact he.ne'

private theorem minor_ne (h : C.Accepted) (i : Fin (n+1)) : (C.minor i : ℝ) ≠ 0 := by
  exact_mod_cast right_ne_zero_of_mul (C.product_ne h i)

/-- The pivot really has the requested sign at every weight. -/
theorem pivot_sign (h : C.Accepted) (i : Fin (n+1)) :
    if C.negative i then C.pivot i < 0 else 0 < C.pivot i := by
  have hn := sq_pos_of_ne_zero (C.minor_ne h i)
  have he : C.pivot i = ((C.minor (i.val+1) * C.minor i : ℤ) : ℝ) / (C.minor i : ℝ)^2 := by
    rw [Int.cast_mul,pivot]
    field_simp [C.minor_ne h i]
  rw [he]
  have hs := C.sign h i
  by_cases h' : C.negative i = true
  · rw [ite_eq_left h'] at hs ⊢
    apply div_neg_of_neg_of_pos _ hn
    exact_mod_cast hs
  · rw [ite_eq_right h'] at hs ⊢
    apply div_pos _ hn
    exact_mod_cast hs

/-- No division by a zero pivot will occur. -/
theorem pivot_ne (h : C.Accepted) (i : Fin (n+1)) : C.pivot i ≠ 0 := by
  have he := C.pivot_sign h i
  split at he
  · exact he.ne
  · exact he.ne'

/-- Initial condition. -/
theorem pivot_zero : C.pivot 0 = (C.diag 0 : ℝ) := by
  change (C.minor 1 : ℝ) / C.minor 0 = _
  rw [first]
  simp [minor,run]

/-- Each new pivot subtracts the previous Schur-complement term. -/
theorem pivot_step (h : C.Accepted) (i : Fin n) :
    C.pivot i.succ = (C.diag (i.val+1) : ℝ) - C.square (i.val+1) / C.pivot i.castSucc := by
  change (C.minor (i.val+2) : ℝ) / C.minor (i.val+1) =
    _ - _ / ((C.minor (i.val+1) : ℝ) / C.minor i)
  rw [step,Int.cast_sub,Int.cast_mul,Int.cast_mul,div_div_eq_mul_div,sub_div]
  have hh : (C.minor (i.val+1) : ℝ) ≠ 0 := C.minor_ne h i.succ
  rw [mul_div_cancel_right₀ _ hh]

end Cert

end Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric
