/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Exact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A literal frequency threshold for successively doubled counting registers
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Doubling

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Adaptive

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend

/-- Observed number of periods after identifying the two peaks z and P-z.
This integer, computable from the label alone, drives the stopping rule. -/
def fold (z : Fin P) := min z.val (P - z.val)

/-- Reflection keeps each folded frequency in the first half-period. -/
theorem fold_le (z : Fin P) : 2 * fold z ≤ P := by
  unfold fold
  omega

/-- Folding leaves the observed sine, including its sign, unchanged. -/
theorem reflected (z : Fin P) :
    Real.sin (pi*(fold z:ℝ)/P) = Real.sin (pi*(z.val:ℝ)/P) := by
  have hp : 0 < (P:ℝ) := by exact_mod_cast (show 0 < P from Nat.zero_lt_of_lt z.isLt)
  unfold fold
  rcases le_total z.val (P-z.val) with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h,Nat.cast_sub z.isLt.le,
    show pi*((P:ℝ)-z.val)/P = pi - pi*z.val/P by field_simp,Real.sin_pi_sub]

/-- Scale the estimated amplitude back into bin units. -/
def observed (z : Fin P) : ℝ := P * sqrt (aeEstimate P z)

/-- The folded bin and the observed amplitude are uniformly comparable.
A stop at B ensures observed amplitude at least 2B; amplitude at least
πB is sufficient to stop. -/
theorem compare (z : Fin P) : 2*(fold z:ℝ) ≤ observed z ∧ observed z ≤ pi*fold z := by
  have hp : 0 < (P:ℝ) := by exact_mod_cast (show 0 < P from Nat.zero_lt_of_lt z.isLt)
  have hx : pi*(fold z:ℝ)/P ≤ pi/2 := by
    rw [div_le_iff₀ hp]
    have hu : 2*(fold z:ℝ) ≤ P := by exact_mod_cast fold_le z
    linarith only [mul_le_mul_of_nonneg_left hu Real.pi_pos.le]
  have hl := Real.mul_le_sin (by positivity) hx
  have h := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (hx.trans (by linarith [Real.pi_pos] : pi/2 ≤ pi))
  rw [observed,aeEstimate,Real.sqrt_sq_eq_abs,← reflected,abs_of_nonneg h]
  constructor
  · have he : (2:ℝ)/pi * (pi*fold z/P) = 2*fold z/P := by field_simp
    rw [he,div_le_iff₀ hp] at hl
    rwa [mul_comm (P:ℝ)]
  · have hu := Real.sin_le (by positivity : 0 ≤ pi*(fold z:ℝ)/P)
    rw [le_div_iff₀ hp] at hu
    rwa [mul_comm (P:ℝ)]

/-- No trigger at the constant-frequency label. -/
theorem zero_bin (hP : 0 < P) : fold (⟨0,hP⟩ : Fin P) = 0 := by
  simp [fold]

end Qatlib.Papers.QSearchBoyer96.MainResults.Doubling
