/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Exact
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Remove the overall cubic coefficient from both logarithms
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real

/-- Inverse coefficient parameter for a fixed arity. -/
def epsilon (q : ℕ) := 1/(3*(q:ℝ)-2)

/-- Ratio of the quadratic coefficient with sign reversed to the cubic one. -/
def shape (q : ℕ) := 2+epsilon q

/-- The two coefficient relations of the triple family. -/
def Ratios (P : Cubic) (c : ℝ) := P.B = -c*P.A ∧ P.C = (2*c-3)*P.A

/-- The normalized axis. -/
def depth (c a b x : ℝ) := x+(a+b)-c

/-- The normalized secant. -/
def span (c a b : ℝ) := 2*c-3-c*(a+b)+(a+b)^2-a*b

/-- The normalized quadratic root. -/
def root (c a b x : ℝ) := √(depth c a b x^2+2*span c a b)

/-- Dimensionless first logarithm argument. -/
def along (c a b x : ℝ) := root c a b x+depth c a b x

/-- Dimensionless second logarithm argument. -/
def across (c a b x : ℝ) :=
  (root c a b 1*root c a b x+depth c a b 1*depth c a b x+2*span c a b)/(1-x)

variable {P : Cubic} {c a b : ℝ} {q : ℕ}

/-- The inverse parameter lies in the interval required for strict monotonicity. -/
theorem epsilon_range (hq : 3 ≤ q) : epsilon q ∈ Set.Ioo (0:ℝ) 1 := by
  have he : 1 < 3*(q:ℝ)-2 := by linarith only [show (3:ℝ) ≤ q by exact_mod_cast hq]
  exact ⟨one_div_pos.mpr (zero_lt_one.trans he),
    (div_lt_iff₀ (zero_lt_one.trans he)).mpr (by simpa using he)⟩

/-- Matching the coefficients uses only the original positive arity condition. -/
theorem ratios (hq : 3 ≤ q) (s : ℝ) : Ratios (auxiliary q s) (shape q) := by
  have hz : 0 < 3*(q:ℝ)-2 := by linarith only [show (3:ℝ) ≤ q by exact_mod_cast hq]
  have he : epsilon q*(3*(q:ℝ)-2) = 1 := div_mul_cancel₀ _ hz.ne'
  simp only [Ratios,auxiliary,shape]
  constructor
  · linear_combination (s/(1-s)/3) * he
  · linear_combination (-2*(s/(1-s))/3) * he

/-- Normalize the linear part. -/
theorem rescale_axis (h : Ratios P c) (a b x : ℝ) :
    P.axis a b x = P.A*depth c a b x := by
  rw [Cubic.axis,Cubic.bend,h.1,depth]
  ring

/-- Normalize the secant. -/
theorem rescale_span (h : Ratios P c) (a b : ℝ) :
    P.secant a b = P.A*span c a b := by
  rw [Cubic.secant,Cubic.bend,h.1,h.2,span]
  ring

/-- Normalize the positive root. -/
theorem rescale_radius (h : Ratios P c) (hp : 0 < P.A) (a b x : ℝ) :
    P.radius a b x = P.A*root c a b x := by
  rw [Cubic.radius,Cubic.residual,rescale_axis h,rescale_span h,
    show (P.A*depth c a b x)^2+2*P.A*(P.A*span c a b) =
      P.A^2*(depth c a b x^2+2*span c a b) by ring,
    sqrt_mul (sq_nonneg _),sqrt_sq hp.le,root]

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
