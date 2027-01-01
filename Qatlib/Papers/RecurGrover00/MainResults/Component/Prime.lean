/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Component.Moments

@[expose] public section

/-!
# Relation to the primed variables of Eqs. (3.5)–(3.6)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Component

open Qatlib.Foundations.PureStateMath
open Finset

variable {I : Type} [Fintype I]

/-- Rescale only in the support. The value assigned outside the support has
zero weight in every weighted sum. -/
def primed (η a : QState I) (i : I) : ℂ := a i / η i

/-- The weighted first moment in (3.14) or (3.15) is the overlap quotient. -/
theorem mean_prime (η a : QState I) :
    (∑ i, (Complex.normSq (η i) : ℂ) * primed η a i) / (mass η : ℂ) = mean η a := by
  unfold mean overlap primed
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : η i = 0
  · simp [h]
  rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
  field_simp

/-- The usual weighted variance on a support with no zeros. -/
def variance (η a : QState I) : ℝ :=
  (∑ i, ‖η i‖ ^ 2 * ‖primed η a i - mean η a‖ ^ 2) / mass η

/-- On every nonzero reference coordinate the residual is the rescaled
deviation multiplied by that reference coordinate. -/
theorem residual_prime (η a : QState I) (i : I) (h : η i ≠ 0) :
    residual η a i = η i * (primed η a i - mean η a) := by
  rw [residual, primed, mul_sub, mul_div_cancel₀ _ h]

/-- The weight times the variance agrees with the residual norm squared
under the hypotheses used for the primed coordinates in the paper. -/
theorem variance_prime (η a : QState I) (h : ∀ i, η i ≠ 0) (hw : mass η ≠ 0) :
    mass η * variance η a = mass (residual η a) := by
  rw [variance, mul_div_cancel₀ _ hw, mass]
  apply sum_congr rfl
  intro i _
  rw [residual_prime η a i (h i), norm_mul, mul_pow]

end Qatlib.Papers.RecurGrover00.MainResults.Component
