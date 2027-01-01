/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Brackets
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One-sided polynomial comparisons using a rigorous tilt allowance
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite

open Real

open Critical BushGap Finset Filter Oscillator
open scoped Topology

variable {n i j k l m p : ℕ} {s a b h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g c : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ} {D : Grid}
variable {A B : Sheet}
variable {H : (ℕ → ℝ) → ℝ}

namespace NumberData

/-- Scaling map from integer certificate data to the real coefficients. -/
def real (x : ℤ) : ℝ := (x:ℝ)/(den:ℝ)

/-- The fixed integer denominator is positive. -/
theorem den_pos : (0:ℝ) < den := by norm_num [den]

/-- A common rational tilt, used on both sides of the comparison. -/
def tilt := real 1206821791035

/-- The tolerance covering one unit of rational rounding. -/
def unit := real 1

/-- A single unit of rounding in the tilt can be absorbed by one unit
each in the constant and quadratic terms, on the entire real line. -/
theorem linear_error (x : ℝ) : |(bias-tilt)*x| ≤ unit*(x^2+1) := by
  have hu : 0 < unit := by norm_num [unit,real,den]
  have hh : |bias-tilt| ≤ unit := by
    have hh := bias_bounds
    unfold tilt unit real
    norm_num [den] at hh ⊢
    exact abs_le.mpr ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
  rw [abs_mul]
  apply mul_le_mul hh _ (abs_nonneg _) hu.le
  have hx := sq_nonneg (|x|-1)
  rw [sub_sq,sq_abs] at hx
  linarith only [hx,sq_nonneg x]

/-- A comparison sheet with a fixed positive linear-square weight. -/
def model (w t c u p : ℝ) : Sheet := ⟨w,t,c,u,p,1/2,tilt⟩

/-- Exact expansion of the comparison polynomial. -/
theorem expanded (w t c u p x : ℝ) :
    (model w t c u p).polynomial x =
      u*x^4+(1/2-2*u*p)*x^2-tilt*x+(c+u*p^2+tilt^2/2) := by
  rw [Sheet.polynomial]
  dsimp only [model]
  ring

/-- Polynomial after deducting the harmonic scale of the spin. -/
theorem residual_eq (hs : 0 < σ) (a x : ℝ) :
    residual σ a x =
      fourthPower*x^4+(a-kineticRate/(4*σ^4))*x^2-bias*x := by
  rw [residual,quartic,Hermite.slope]
  field_simp
  ring

/-- Sufficient real inequalities for a lower comparison. -/
theorem below {w t c u p : ℝ} (hw : 0 < w) (ht : t ≤ Hermite.slope w)
    (hc : c+u*p^2+tilt^2/2 ≤ -unit) (hu : u ≤ fourthPower)
    (hp : 1/2-2*u*p+unit ≤ a-kineticRate/(4*w^4)) : (model w t c u p).Below a := by
  refine ⟨ht,fun x => ?_⟩
  rw [expanded,show (model w t c u p).width = w from rfl,residual_eq hw]
  linarith only [hc,mul_le_mul_of_nonneg_right hu (pow_nonneg (sq_nonneg x) 2),
    mul_le_mul_of_nonneg_right hp (sq_nonneg x),(abs_le.mp (linear_error x)).2]

/-- Sufficient real inequalities for an upper comparison. -/
theorem above {w t c u p : ℝ} (hw : 0 < w) (ht : Hermite.slope w ≤ t)
    (hc : unit ≤ c+u*p^2+tilt^2/2) (hu : fourthPower ≤ u)
    (hp : a-kineticRate/(4*w^4)+unit ≤ 1/2-2*u*p) : (model w t c u p).Above a := by
  refine ⟨ht,fun x => ?_⟩
  rw [expanded,show (model w t c u p).width = w from rfl,residual_eq hw]
  linarith only [hc,mul_le_mul_of_nonneg_right hu (pow_nonneg (sq_nonneg x) 2),
    mul_le_mul_of_nonneg_right hp (sq_nonneg x),(abs_le.mp (linear_error x)).1]

end NumberData

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
