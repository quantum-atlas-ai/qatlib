/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Quadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform linear cutoff bounds for the three quadratic actions
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Fock
open WithLp


/-- The squared norm of the finite lowering matrix is at most the
dimension. This uses the exact number diagonal of its Gram matrix. -/
theorem lower_norm (D : ℕ) : ‖oscillatorLowering D‖^2 ≤ D := by
  rw [sq,← CStarRing.norm_star_mul_self,Matrix.star_eq_conjTranspose,
    oscillator_raise_lower,Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg D)).mpr fun i => ?_
  simp

/-- A sum of the two ladder directions has norm at most twice the
norm of lowering. -/
theorem plus_norm (D : ℕ) : ‖plus D‖ ≤ 2 * ‖oscillatorLowering D‖ := by
  unfold plus raising
  rw [← Matrix.star_eq_conjTranspose]
  exact (norm_add_le _ _).trans_eq (by rw [norm_star,two_mul])

/-- The corresponding difference satisfies the same norm bound. -/
theorem minus_norm (D : ℕ) : ‖minus D‖ ≤ 2 * ‖oscillatorLowering D‖ := by
  unfold minus raising
  rw [← Matrix.star_eq_conjTranspose]
  exact (norm_sub_le _ _).trans_eq (by rw [norm_star,two_mul])

/-- Any quadratic product of the unnormalized directions has norm
at most four times the cutoff dimension. -/
theorem pair_norm {D : ℕ} {X Y : Op D}
    (hx : ‖X‖ ≤ 2 * ‖oscillatorLowering D‖)
    (hy : ‖Y‖ ≤ 2 * ‖oscillatorLowering D‖) : ‖X*Y‖ ≤ 4*D := by
  refine (norm_mul_le _ _).trans ((mul_le_mul hx hy (norm_nonneg _) (by positivity)).trans ?_)
  nlinarith [lower_norm D]

/-- The normalized potential generator has norm at most D. -/
theorem potential_norm (D : ℕ) : ‖potential D‖ ≤ D := by
  rw [potential,norm_smul,sq,norm_div,norm_neg,Complex.norm_I]
  norm_num
  linarith [pair_norm (plus_norm D) (plus_norm D)]

/-- The normalized kinetic generator has norm at most D. -/
theorem kinetic_norm (D : ℕ) : ‖kinetic D‖ ≤ D := by
  rw [kinetic,norm_smul,sq,norm_div,Complex.norm_I]
  norm_num
  linarith [pair_norm (minus_norm D) (minus_norm D)]

/-- The chosen mixed generator obeys the same linear cutoff bound. -/
theorem mixed_norm (D : ℕ) : ‖mixed D‖ ≤ D := by
  rw [mixed,norm_smul,norm_div]
  norm_num
  linarith [norm_add_le (plus D * minus D) (minus D * plus D),
    pair_norm (plus_norm D) (minus_norm D),pair_norm (minus_norm D) (plus_norm D)]

/-- Uniform cutoff norm bound for either physical direction. -/
theorem Axis.norm_le (a : Axis) (D : ℕ) : ‖a.op D‖ ≤ D := by
  cases a
  · exact potential_norm D
  exact kinetic_norm D

/-- On a normalized low vector, the coefficient bound uses m+2
instead of D, uniformly in the cutoff. -/
theorem action_norm {X : Family} (hl : Local 2 X) (hx : ∀ d, ‖X d‖ ≤ d)
    {D m : ℕ} {v : State} (hv : Low m v) (hn : ‖v‖ ≤ 1) (hd : m+2 ≤ D) :
    ‖lift (X D) v‖ ≤ (m:ℝ)+2 := by
  rw [hl.eq hv hd le_rfl,norm_lift]
  refine (norm_state _ _).trans ?_
  have he := mul_le_of_le_one_right (norm_nonneg (X (m+2))) ((norm_cut (m+2) v).trans hn)
  exact he.trans (by simpa using hx (m+2))

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
