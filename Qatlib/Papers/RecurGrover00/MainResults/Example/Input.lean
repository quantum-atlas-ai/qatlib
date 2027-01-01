/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Equal.Time

@[expose] public section

/-!
# A two-coordinate family testing the matched-angle expansion
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Example

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt cos sin)
variable {w : ℝ}

/-- One marked and one unmarked state. -/
abbrev Register := StateIndex Unit Unit

/-- Reference column of the preparation used in Eq. (2.2). -/
def reference (w : ℝ) : QState Register :=
  Sum.elim (fun _ => sqrt w) (fun _ => sqrt (1-w))

/-- The two coordinates have equal modulus. -/
def h : ℝ := sqrt 2 / 2

/-- The initial state uses a quarter-quadrant phase on the unmarked coordinate. -/
def input : QState Register := Sum.elim (fun _ => h) (fun _ => phase (pi/4)*h)

/-- The real scale of each input coordinate. -/
theorem half_sq : h^2 = 1/2 := by
  rw [h,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

/-- This phase choice has positive half-sine. -/
theorem angle : 0 < sin (pi/2/2) := by
  apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_pos]

/-- The initial vector is a legal preparation. -/
theorem normalized_input : Normalized input := by
  rw [Normalized,Fintype.sum_sum_type]
  simp only [input,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,norm_mul,phase_norm,
    one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,half_sq]
  norm_num

/-- Both input and reference are physical for every weight in the unit interval. -/
theorem normalized_ref (hw : 0 ≤ w) (hu : w ≤ 1) : Normalized (reference w) := by
  rw [Normalized,Fintype.sum_sum_type]
  simp only [reference,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hw,Real.sq_sqrt (sub_nonneg.mpr hu)]
  ring

/-- The reference actually has the prescribed marked mass. -/
theorem weight (hw : 0 ≤ w) : mass (good (reference w)) = w := by
  simp [mass, good, reference, Complex.norm_real,Real.sq_sqrt hw]

end Qatlib.Papers.RecurGrover00.MainResults.Example
