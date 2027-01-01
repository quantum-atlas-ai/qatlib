/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TieContraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform marginal error at every step

During the first n³ proposals the change of target alone suffices.
From then on the uniform-site contraction keeps the error at most
the reciprocal of the number of bits.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Ties

variable {n t : ℕ}

/-- A bound with an initial linear growth phase and a uniform cap. -/
def budget (n t : ℕ) := min ((t:ℝ)/n^4) (1/(n:ℝ))

private theorem late (hn : 0 < n) (ht : t+1 ≤ n^5) (hu : n^3 ≤ t+1) :
    factor n (bath n (t+1)).rate ≤ 1-1/(n:ℝ)^3 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : (n:ℝ)^3 ≤ (t:ℝ)+1 := by exact_mod_cast hu
  rw [factor,rate_eq hn ht,rate,Nat.cast_add,Nat.cast_one,sub_sub_cancel]
  apply sub_le_sub_left
  field_simp
  exact h

/-- The expected contraction offsets the change in the equilibrium
target at every scheduled step. -/
theorem budget_next (hn : 0 < n) (ht : t+1 ≤ n^5) :
    factor n (bath n (t+1)).rate*(budget n t + 1/(n:ℝ)^4) ≤ budget n (t+1) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hf := factor_bounds hn (bath n (t+1))
  have early : factor n (bath n (t+1)).rate*(budget n t + 1/(n:ℝ)^4) ≤
      ((t+1:ℕ):ℝ)/n^4 := by
    rw [Nat.cast_add,Nat.cast_one,add_div]
    have hb : 0 ≤ budget n t := le_min (by positivity) (by positivity)
    exact (mul_le_of_le_one_left (by positivity) hf.2).trans
      (add_le_add (min_le_left _ _) le_rfl)
  refine le_min early ?_
  rcases le_total (t+1) (n^3) with h|h
  · exact early.trans ((div_le_div_of_nonneg_right (show
      ((t+1:ℕ):ℝ) ≤ (n:ℝ)^3 by exact_mod_cast h) (by positivity : (0:ℝ) ≤ (n:ℝ)^4)).trans_eq (by field_simp))
  · calc
      _ ≤ factor n (bath n (t+1)).rate*(1/(n:ℝ) + 1/(n:ℝ)^4) :=
        mul_le_mul_of_nonneg_left (add_le_add (min_le_right _ _) le_rfl) hf.1
      _ ≤ (1-1/(n:ℝ)^3)*(1/(n:ℝ) + 1/(n:ℝ)^4) :=
        mul_le_mul_of_nonneg_right (late hn ht h) (by positivity)
      _ = 1/(n:ℝ)-1/(n:ℝ)^7 := by field_simp; ring
      _ ≤ _ := sub_le_self _ (by positivity)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Ties
