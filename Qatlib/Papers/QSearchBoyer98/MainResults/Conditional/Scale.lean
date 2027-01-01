/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Critical.Reserve
public import Qatlib.Papers.QSearchBoyer98.MainResults.Optimal.Series
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Normalized windows before and after the critical stage
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Conditional

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}



open Real (sin cos)
variable {x y a r : ℝ}

/-- The doubled Grover angle and the cap in units of the critical
width. A physical table supplies the cap bounds below. -/
structure Parameters where
  angle : ℝ
  cap : ℝ
  pos : 0 < angle
  upper : angle ≤ 2*pi/3
  capped : 1 ≤ cap
  sparse_cap : sin angle ≤ 0.41 → 1.9 ≤ cap

/-- Multiplying an iteration charge by this number expresses that
charge in units of the critical width. -/
def scale (p : Parameters) := sin p.angle

variable {p : Parameters}

theorem scale_pos (p : Parameters) : 0 < scale p :=
  Real.sin_pos_of_pos_of_lt_pi p.pos (by linarith [p.upper,Real.pi_pos])

theorem scale_le (p : Parameters) : scale p ≤ 1 := Real.sin_le_one _

/-- An early stage beyond the first can occur only with an angle
less than one third of a turn of length π. -/
theorem early_angle (hs : scale p < 5/6) : p.angle < pi/3 := by
  have hg : 5/6 < sin (pi/3) := by
    rw [Real.sin_pi_div_three]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  by_contra! hl
  unfold scale at hs
  rcases le_total p.angle (pi/2) with hu | hu
  · exact hs.not_ge (hg.le.trans (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) hu hl))
  rw [← Real.sin_pi_sub p.angle] at hs
  exact hs.not_ge (hg.le.trans (Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos]) (by linarith) (by linarith [p.upper])))

theorem sixth (hs : scale p < 1/2) : p.angle < pi/6 := by
  have hh := early_angle (p := p) (by linarith)
  by_contra! he
  unfold scale at hs
  have hh' := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) he
  rw [Real.sin_pi_div_six] at hh'
  linarith

/-- The small-scale envelope follows from a cubic sine lower bound. -/
theorem angle_bound (hs : scale p ≤ 0.41) :
    p.angle ≤ scale p + 0.2*scale p^3 ∧
    scale p + 0.2*scale p^3 ≤ 1.034*scale p := by
  have hp := scale_pos p
  have he : scale p^3 ≤ 0.41^2*scale p := by
    nlinarith only [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hp.le hs 2) hp.le]
  let a := scale p + 0.2*scale p^3
  have ha : 0 < a := by unfold a; positivity
  have hu : a ≤ 1.034*scale p := by unfold a; linarith
  refine ⟨?_,hu⟩
  have h3 : a^3 ≤ (1.034*scale p)^3 := pow_le_pow_left₀ ha.le hu 3
  have hl : scale p ≤ sin a := by
    have hd := Real.sin_ge_sub_cube ha.le
    have heq : a = scale p + 0.2*scale p^3 := rfl
    linarith only [hd,heq,h3,pow_pos hp 3]
  change p.angle ≤ a
  by_contra! ht
  exact hl.not_gt (Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith [Real.pi_pos]) (by linarith [sixth (p := p) (by linarith),Real.pi_pos]) ht)

/-- Cost of replacing the cosine at one step by one. -/
theorem cosine_bound (hs : scale p ≤ 0.41) :
    1 - cos p.angle ≤ 0.53*scale p^2 := by
  have hc := Real.cos_pos_of_mem_Ioo (x := p.angle)
    ⟨by linarith [p.pos,Real.pi_pos],by linarith [sixth (p := p) (by linarith),Real.pi_pos]⟩
  have he : scale p^2 + cos p.angle^2 = 1 := Real.sin_sq_add_cos_sq _
  have hl : 0.91 ≤ cos p.angle := by nlinarith [scale_pos p]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (Real.cos_le_one p.angle)),
    he,sq_nonneg (scale p)]

end Qatlib.Papers.QSearchBoyer98.MainResults.Conditional
