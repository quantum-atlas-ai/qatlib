/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Latin.Regular
public import Qatlib.Papers.QAOABddOcc14.MainResults.Signs.Strict
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Testing the finite-degree reading of Equations (53)–(54)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Latin

open Incidence

variable {r D : ℕ}

open Real (pi)

/-- The coefficient of m in (54). -/
def target (D : ℕ) : ℝ := 1/2 + 1 / (2 * Real.sqrt (3 * Real.exp 1) * Real.sqrt D)

/-- The actual fraction of satisfied constraints averaged over signs
and output measurements for a regular linear system. -/
def profile (D : ℕ) (γ : ℝ) : ℝ :=
  1/2 + 1/2 * Real.sin γ * Real.cos γ ^ (3*D)

/-- At any finite positive degree parameter the trigonometric profile
lies strictly below the optimized asymptotic expression, at every angle. -/
theorem profile_lt (hD : 0 < D) (γ : ℝ) : profile D γ < target D := by
  have h := (le_abs_self _).trans_lt (Signs.finite_factor (3*D) (by omega) γ)
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_right_comm (3:ℝ),Real.sqrt_mul (by positivity)] at h
  have he : 1 / (2 * Real.sqrt (3 * Real.exp 1) * Real.sqrt D) =
      1/2 * (1 / (Real.sqrt (3 * Real.exp 1) * Real.sqrt D)) := by
    rw [mul_assoc]; ring
  rw [target,he,profile,mul_assoc (1/2:ℝ)]
  exact add_lt_add_right (mul_lt_mul_of_pos_left h (by norm_num : (0:ℝ) < 1/2)) _

/-- The score on r copies is exactly the size times the same fraction.
In particular the finite-degree deficit persists as the size grows. -/
theorem mean_eq (r D : ℕ) (γ : ℝ) :
    (system r D).card / (2:ℝ) + meanExp (system r D) (-γ) (pi/4) =
      (system r D).card * profile D γ := by
  rw [Signs.sharp _ D (fun _ hp => exact_degree (is_linear r D) (is_regular r D) hp),
    profile]
  ring

/-- Explicit counterexamples to using (54) as a nonasymptotic lower
bound on the sign-averaged expectation. There is no restriction on the
number of copies, apart from positivity. -/
theorem counterexample (hr : 0 < r) (hD : 0 < D) (γ : ℝ) :
    bounded (system r D) D ∧
    (system r D).card = r * (D+1)^2 ∧
    (system r D).card / (2:ℝ) + meanExp (system r D) (-γ) (pi/4) <
      (system r D).card * target D := by
  refine ⟨(is_regular r D).bounded,count r D,?_⟩
  rw [mean_eq,count]
  exact mul_lt_mul_of_pos_left (profile_lt hD γ) (by positivity)

end Qatlib.Papers.QAOABddOcc14.MainResults.Latin
