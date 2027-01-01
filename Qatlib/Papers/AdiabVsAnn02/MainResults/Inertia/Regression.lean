/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Least squares from exact coordinates of the plotted markers

The regression here is on the visible points of Figure 5, with one
unweighted residual per diamond. It does not infer a spectral model
from the drawing.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia

namespace Plot

/-- Natural-number coordinates allow exact summation of the displayed data. -/
abbrev Data := List (ℕ × ℕ)

/-- The six moments sufficient for a linear least-squares fit. -/
structure Sums where
  /-- Number of points. -/
  n : ℕ
  /-- Sum of the abscissae. -/
  x : ℕ
  /-- Sum of the ordinates. -/
  y : ℕ
  /-- Sum of the squared abscissae. -/
  xx : ℕ
  /-- Sum of coordinate products. -/
  xy : ℕ
  /-- Sum of the squared ordinates. -/
  yy : ℕ
  deriving DecidableEq

/-- Accumulate the coordinate moments without a floating-point calculation. -/
def sums : Data → Sums
  | [] => ⟨0,0,0,0,0,0⟩
  | (x,y)::l =>
    let t := sums l
    ⟨1+t.n,x+t.x,y+t.y,x*x+t.xx,x*y+t.xy,y*y+t.yy⟩

/-- Sum of raw squared vertical residuals at a slope and intercept. -/
def loss (a b : ℝ) : Data → ℝ
  | [] => 0
  | (x,y)::l => ((y:ℝ)-a*x-b)^2 + loss a b l

/-- Residual polynomial evaluated on the sufficient statistics. -/
def poly (s : Sums) (a b : ℝ) :=
  (s.yy:ℝ) - 2*a*s.xy - 2*b*s.y + a^2*s.xx + 2*a*b*s.x + b^2*s.n

/-- The polynomial on the moments equals the sum over actual data points. -/
theorem reduce (a b : ℝ) (l : Data) : loss a b l = poly (sums l) a b := by
  induction l with
  | nil => simp [loss,sums,poly]
  | cons p l ih =>
    rcases p with ⟨x,y⟩
    rw [loss,ih,sums]
    simp only [poly,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
    ring

/-- The normal equations with nonzero spread give a globally optimal line
and exclude equality at any different slope. -/
theorem fit {s : Sums} {a b : ℝ} (hn : 0 < (s.n:ℝ))
    (hp : 0 < (s.n:ℝ)*s.xx - (s.x:ℝ)^2)
    (h₁ : a*s.xx + b*s.x = s.xy) (h₂ : a*s.x + b*s.n = s.y)
    (c d : ℝ) :
    poly s a b ≤ poly s c d ∧ (poly s a b = poly s c d → c = a) := by
  have he : (s.n:ℝ) * (poly s c d - poly s a b) =
      ((s.n:ℝ)*s.xx - (s.x:ℝ)^2) * (c-a)^2 +
        ((c-a)*s.x + (d-b)*s.n)^2 := by
    unfold poly
    rw [← h₁,← h₂]
    ring
  have hu := sq_nonneg ((c-a)*s.x + (d-b)*s.n)
  constructor
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
      ((add_nonneg (mul_nonneg hp.le (sq_nonneg _)) hu).trans_eq he.symm) hn)
  · intro hx
    have hh : ((s.n:ℝ)*s.xx - (s.x:ℝ)^2) * (c-a)^2 ≤ 0 := by
      rw [hx,sub_self,mul_zero] at he
      linarith only [he,hu]
    by_contra hca
    exact hh.not_gt (mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr hca)))

end Plot

end Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia
