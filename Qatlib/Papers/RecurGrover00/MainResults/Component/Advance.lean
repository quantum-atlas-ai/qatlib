/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Component.Projection

@[expose] public section

/-!
# First moments and residual updates for a whole component
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Component

open Qatlib.Foundations.PureStateMath
open Finset

variable {I : Type} [Fintype I]

/-- Weighted means obey the same affine update as the rescaled coordinates. -/
theorem mean_step {η : QState I} (h : mass η ≠ 0) (a : QState I) (c z : ℂ) :
    mean η (advance η a c z) = c - z * mean η a := by
  apply mul_left_cancel₀ (show (mass η : ℂ) ≠ 0 by exact_mod_cast h)
  rw [recover, affine, self, ← recover η a]
  ring

/-- The orthogonal part changes only by a phase when the diagonal action
has unit modulus. The equality also holds if the whole reference vanishes. -/
theorem residual_step (η a : QState I) (c z : ℂ) (i : I) :
    residual η (advance η a c z) i = -z * residual η a i := by
  by_cases h : mass η = 0
  · simp [residual, advance, zero h]
  simp only [residual, mean_step h, advance]
  ring

/-- The exact individual amplitude is determined by the updated mean
and a signed power multiplying the initial residual. -/
theorem individual (η a : QState I) (x : ℕ → QState I) (c : ℕ → ℂ) (z : ℂ)
    (hi : x 0 = a) (hs : ∀ t, x (t+1) = advance η (x t) (c t) z)
    (t : ℕ) (i : I) :
    x t i = η i * mean η (x t) + (-z)^t * residual η a i := by
  have hr : residual η (x t) i = (-z)^t * residual η a i := by
    induction t with
    | zero => simp [hi]
    | succ t ih => rw [hs, residual_step, ih, pow_succ']; ring
  rw [← hr,residual]
  ring

/-- The residual contribution to (3.51) and (3.52) is time independent. -/
theorem conserved (η a : QState I) (c z : ℂ) (hz : ‖z‖ = 1) :
    mass (residual η (advance η a c z)) = mass (residual η a) := by
  simp only [mass, residual_step, norm_mul, norm_neg, hz, one_mul]

end Qatlib.Papers.RecurGrover00.MainResults.Component
