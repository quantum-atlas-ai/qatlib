/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.SupportSeries.Monomial
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A weighted sum of absolute Boolean coefficients
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.SupportSeries

open Finset

variable {J : Type} [DecidableEq J] {S T : Finset J} {i : J}
  {f g : Finset J → ℂ}
variable [Fintype J]

/-- Weight two per distinct physical term, irrespective of repetitions. -/
def mass (f : Finset J → ℂ) := ∑ T : Finset J, (2:ℝ)^T.card * ‖coeff f T‖

omit [DecidableEq J] in
theorem nonneg (f : Finset J → ℂ) : 0 ≤ mass f :=
  sum_nonneg fun _ _ => by positivity

omit [DecidableEq J] in
theorem triangle (f g : Finset J → ℂ) : mass (f+g) ≤ mass f + mass g := by
  rw [mass,mass,mass,← sum_add_distrib]
  refine sum_le_sum fun T _ => ?_
  rw [coeff_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)

omit [DecidableEq J] in
theorem negate (f : Finset J → ℂ) : mass (-f) = mass f := by simp [mass,coeff_neg]

theorem single (S : Finset J) (z : ℂ) : mass (term S z) = 2^S.card * ‖z‖ := by
  rw [mass,sum_eq_single S]
  · simp [coeff_term]
  · intro T _ h
    simp [coeff_term,h]
  · simp

theorem constant (z : ℂ) : mass (fun _ : Finset J => z) = ‖z‖ := by
  have h : (fun _ : Finset J => z) = term ∅ z := by ext; simp [term]
  rw [h,single,card_empty,pow_zero,one_mul]

theorem total {I : Type} (R : Finset I) (v : I → Finset J → ℂ) :
    mass (∑ i ∈ R, v i) ≤ ∑ i ∈ R, mass (v i) := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    exact (constant (J:=J) 0).trans_le (norm_zero.le)
  | @insert i R hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (triangle _ _).trans (add_le_add_right ih _)

end Qatlib.Papers.QImagTime19.MainResults.SupportSeries
