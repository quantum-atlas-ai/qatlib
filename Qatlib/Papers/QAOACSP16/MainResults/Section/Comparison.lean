/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Section.DegreeEntropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Converting the entropy estimate into an L¹–L² comparison

The tangent is taken at a multiple of the absolute value. Choosing
the multiple to match the two means cancels the linear term.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Entropy

open PredicateFour.CSPModel Bonami

private theorem point {t : ℝ} (ht : 0 < t) (x : ℝ) :
    2*x^2 ≤ 2*t*|x| + phi (x^2) + (-2*Real.log t)*x^2 := by
  rcases eq_or_ne x 0 with rfl|hx
  · norm_num [phi]
  have h := tangent (sq_nonneg x) (mul_pos ht (abs_pos.mpr hx))
  rw [Real.log_mul ht.ne' (abs_pos.mpr hx).ne',Real.log_abs] at h
  unfold phi at *
  rw [Real.log_pow] at h ⊢
  push_cast at *
  linarith only [h]

variable {V : Type} [Fintype V] [DecidableEq V]
variable {f : (V → Bool) → ℝ} {k : ℕ}

/-- Lower bound for the entropy in terms of the absolute first moment. -/
theorem lower (f : (V → Bool) → ℝ) (hm : 0 < moment f 2)
    (ha : 0 < uniformExpect (fun x => |f x|)) :
    moment f 2 * (Real.log (moment f 2) - 2*Real.log (uniformExpect fun x => |f x|)) ≤
      ent (fun x => f x ^ 2) := by
  have h := mono fun x => point (div_pos hm ha) (f x)
  rw [uniformExpect_add,uniformExpect_add,uniformExpect_smul,uniformExpect_smul,
    uniformExpect_smul,mul_assoc,div_mul_cancel₀ _ ha.ne',Real.log_div hm.ne' ha.ne'] at h
  unfold ent phi moment at *
  linarith only [h]

/-- The degree k constant in the anti-concentration argument. -/
theorem compare (hf : ∀ T, k < T.card → Walsh.coeff f T = 0) :
    Real.exp (-2*k) * moment f 2 ≤ (uniformExpect fun x => |f x|)^2 := by
  rcases (second_nonneg f).eq_or_lt with hz|hm
  · rw [← hz,mul_zero]
    exact sq_nonneg _
  have ha : 0 < uniformExpect (fun x => |f x|) := by
    apply pos (fun x => abs_nonneg (f x))
    intro h
    have he : f = fun _ => 0 := funext fun x => abs_eq_zero.mp (congrFun h x)
    simp [he,moment,uniformExpect_const] at hm
  have hl := (lower f hm ha).trans (degree hf)
  have hh : Real.log (moment f 2) - 2*Real.log (uniformExpect fun x => |f x|) ≤ 2*k :=
    le_of_mul_le_mul_left (hl.trans_eq (mul_comm _ _)) hm
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) hm.ne',Real.log_exp,Real.log_pow]
  push_cast
  linarith only [hh]

end Qatlib.Papers.QAOACSP16.MainResults.Entropy
