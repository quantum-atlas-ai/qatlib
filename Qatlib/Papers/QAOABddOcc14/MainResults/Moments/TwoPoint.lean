/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Moments.Choose
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push

@[expose] public section

/-!
# The two-point hypercontractive inequality at even exponents
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Moments

open scoped BigOperators


/-- The average over a single sign cancels every odd power. -/
private theorem average_eq (x y : ℝ) (l : ℕ) :
    ((x+y)^(2*l) + (x-y)^(2*l))/2 =
      ∑ j ∈ Finset.range (l+1),
        (y^2)^j * (x^2)^(l-j) * ((2*l).choose (2*j) : ℝ) := by
  let f (j : ℕ) :=
    (y^j * x^(2*l-j) * ((2*l).choose j : ℝ) +
      (-y)^j * x^(2*l-j) * ((2*l).choose j : ℝ))/2
  have ho (i : ℕ) : f (2*i+1) = 0 := by
    unfold f
    rw [Odd.neg_pow (show Odd (2*i+1) from ⟨i,rfl⟩)]
    ring
  rw [add_comm x y,sub_eq_add_neg,add_comm x (-y),add_pow,add_pow,
    ← Finset.sum_add_distrib,div_eq_mul_inv,Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  change ∑ i ∈ Finset.range (2*l+1), f i = _
  rw [even_sum _ ho]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold f
  rw [Even.neg_pow (even_two_mul j),show 2*l-2*j=2*(l-j) by omega,
    pow_mul y,pow_mul x]
  ring

/-- Average of the two possible outputs at one coordinate. -/
theorem two_point (l : ℕ) (x y : ℝ) :
    ((x+y)^(2*l) + (x-y)^(2*l))/2 ≤
      (x^2 + ((2*l-1:ℕ):ℝ) * y^2)^l := by
  rw [average_eq,add_comm (x^2),add_pow]
  apply Finset.sum_le_sum
  intro i _
  have h : ((2*l).choose (2*i) : ℝ) ≤ (l.choose i : ℝ) * ((2*l-1:ℕ):ℝ)^i := by
    exact_mod_cast even_choose l i
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ (y^2)^i * (x^2)^(l-i) by positivity)).trans_eq ?_
  rw [mul_pow]; ring

end Qatlib.Papers.QAOABddOcc14.MainResults.Moments
