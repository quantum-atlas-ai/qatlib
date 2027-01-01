/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.SupportSeries.Mass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Submultiplicativity when repeated filter labels are charged once
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.SupportSeries

open Finset

variable {J : Type} [DecidableEq J] {S T : Finset J} {i : J}
  {f g : Finset J → ℂ}
variable [Fintype J]

theorem pair (S T : Finset J) (z u : ℂ) :
    mass (term S z * term T u) ≤ (2^S.card * ‖z‖) * (2^T.card * ‖u‖) := by
  rw [term_mul,single,norm_mul]
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (card_union_le S T)
  rw [pow_add] at h
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ‖z‖*‖u‖)).trans_eq (by ring)

theorem term_bound (S : Finset J) (z : ℂ) (g : Finset J → ℂ) :
    mass (term S z * g) ≤ 2^S.card * ‖z‖ * mass g := by
  calc
    _ = mass (∑ T : Finset J, term S z * term T (coeff g T)) := by rw [← mul_sum,← expand]
    _ ≤ _ := total _ _
    _ ≤ 2^S.card * ‖z‖ * mass g := by
      conv_rhs => rw [mass, mul_sum]
      exact sum_le_sum fun T _ => pair _ _ _ _

theorem product (f g : Finset J → ℂ) : mass (f*g) ≤ mass f * mass g := by
  calc
    _ = mass (∑ S : Finset J, term S (coeff f S) * g) := by rw [← sum_mul,← expand]
    _ ≤ _ := total _ _
    _ ≤ mass f * mass g := by
      conv_rhs => rw [mass, sum_mul]
      exact sum_le_sum fun S _ => term_bound _ _ _

theorem enabled_bound (i : J) (f : Finset J → ℂ) :
    mass (term {i} 1 * f) ≤ 2 * mass f := by
  simpa using term_bound {i} 1 f

end Qatlib.Papers.QImagTime19.MainResults.SupportSeries
