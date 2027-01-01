/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Example.Clock
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Interior sign-rotation clocks with arbitrarily small positive weight
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.OddClock

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
variable {β w : ℝ}

/-- The half frequency has an odd denominator in units of π. -/
def angle (n : ℕ) : ℝ := pi/(2*n+1)

/-- Weight parameter yielding the prescribed frequency. -/
def weight (n : ℕ) : ℝ := sin (angle n)^2

/-- The half frequency lies strictly between zero and π/2. -/
theorem range {n : ℕ} (hn : 1 ≤ n) : 0 < angle n ∧ angle n < pi/2 := by
  have hx : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold angle
  refine ⟨by positivity,?_⟩
  rw [div_lt_iff₀ (by positivity : 0 < 2*(n:ℝ)+1)]
  nlinarith [Real.pi_pos]

/-- The desired weight is interior, and the actual frequency is twice
the chosen angle. -/
theorem frequency {n : ℕ} (hn : 1 ≤ n) :
    0 < weight n ∧ weight n < 1 ∧ ω pi pi (weight n) = 2*angle n := by
  obtain ⟨ha,hb⟩ := range hn
  have hs := Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo (x := angle n) ⟨by linarith [Real.pi_pos],hb⟩
  have hw : 0 < weight n := pow_pos hs 2
  have hu : weight n < 1 := by
    unfold weight
    linarith only [Real.sin_sq_add_cos_sq (angle n),sq_pos_of_pos hc]
  refine ⟨hw,hu,?_⟩
  rw [arcsine hw.le hu.le (show 0 ≤ sin (pi/2) by simp),Real.sin_pi_div_two,one_mul,
    weight,Real.sqrt_sq hs.le,Real.arcsin_sin (by linarith [Real.pi_pos]) hb.le]

/-- An odd clock of sufficiently long period fits every positive cutoff. -/
theorem small {δ : ℝ} (hδ : 0 < δ) : ∃ n : ℕ, 1 ≤ n ∧ weight n < δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (1:ℝ) (pi / sqrt δ))
  have hm : 1 ≤ n := by exact_mod_cast (le_max_left _ _).trans hn.le
  have hp := Real.sqrt_pos.mpr hδ
  have hs := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt hn)
  obtain ⟨ha,hb⟩ := range hm
  have hu : angle n < sqrt δ := by
    rw [angle,div_lt_iff₀ (by positivity : 0 < 2*(n:ℝ)+1)]
    nlinarith [Real.pi_pos]
  refine ⟨n,hm,?_⟩
  have hr := Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])
  have hx := (Real.sin_le ha.le).trans_lt hu
  unfold weight
  nlinarith [Real.sq_sqrt hδ.le]

end Qatlib.Papers.RecurGrover00.MainResults.OddClock
