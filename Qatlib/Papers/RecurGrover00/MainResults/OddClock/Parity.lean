/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.OddClock.Angles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

@[expose] public section

/-!
# No lattice point hits a zero of cosine on an odd clock
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.OddClock

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
variable {β w : ℝ}

/-- No multiple of the chosen half frequency is a zero of cosine. -/
theorem nonzero (n j : ℕ) : cos (angle n * j) ≠ 0 := by
  intro h
  obtain ⟨m,hm⟩ := Real.cos_eq_zero_iff.mp h
  rw [angle,div_mul_eq_mul_div] at hm
  have hc := (div_eq_div_iff (by positivity : 2*(n:ℝ)+1 ≠ 0)
    (by norm_num : (2:ℝ) ≠ 0)).mp hm
  have hd : 2*(j:ℝ) = (2*(m:ℝ)+1)*(2*(n:ℝ)+1) := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    linear_combination hc
  have he : 2*(j:ℤ) = (2*m+1)*(2*(n:ℤ)+1) := by exact_mod_cast hd
  have hf : 2*((j:ℤ)-(2*m+1)*n-m) = 1 := by linarith
  omega

/-- The reference-prepared shifted sine misses its real maximum at every
integer step, with no restriction on how late the measurement occurs. -/
theorem missed (n t : ℕ) :
    sin (2*angle n/2+2*angle n*t)^2 < 1 := by
  have hh := sq_pos_of_ne_zero (nonzero n (2*t+1))
  rw [show angle n * ((2*t+1:ℕ):ℝ) = 2*angle n/2+2*angle n*t by push_cast; ring] at hh
  linarith only [Real.sin_sq_add_cos_sq (2*angle n/2+2*angle n*t),hh]

/-- The requested half-period difference is an odd multiple of a quarter
and hence cannot separate two integer readout times. -/
theorem gap (n : ℕ) :
    ¬ ∃ i j : ℕ, (j:ℝ)-i = pi/(2*(2*angle n)) := by
  have hq : pi/(2*(2*angle n)) = (2*n+1:ℝ)/4 := by
    unfold angle
    field_simp
    norm_num
  rintro ⟨i,j,h⟩
  rw [hq] at h
  have he : 4*(j:ℝ)-4*(i:ℝ)=2*n+1 := by linarith
  have hf : 4*(j:ℤ)-4*(i:ℤ)=2*n+1 := by exact_mod_cast he
  omega

end Qatlib.Papers.RecurGrover00.MainResults.OddClock
