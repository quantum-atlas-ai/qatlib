/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LocAdiabSrch01.MainResults.SearchMovingFrame
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bounded angular coordinates of the inverse schedule

Eq. (18) of [RolandCerf2002] permits bounded sine and cosine
coordinates built directly from the gap. Their derivatives are
particularly simple at the prescribed local speed. No extension
of the tangent function outside its principal branch is needed.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LocAdiabSrch01.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open GapSchedule
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

open Set

/-- Cosine of the angle in the inverse schedule. -/
def angleCos (R s : ℝ) := 1 / (Real.sqrt R * gap R s)

/-- Sine of the angle in the inverse schedule. -/
def angleSin (R s : ℝ) := Real.sqrt (R-1) * (2*s-1) * angleCos R s

/-- Angular speed in units of the minimum gap. -/
def rotationScale (ε R : ℝ) := angularSpeed ε R * Real.sqrt R

variable {R ε t : ℝ} {σ : ℝ → ℝ}

private theorem gap_form (hR : 1 < R) (s : ℝ) :
    R * gapSq R s = 1 + (R-1)*(2*s-1)^2 := by
  have hp : 0 < R := by linarith
  rw [gapSq]
  field_simp
  ring

/-- The two bounded angle coordinates lie on a circle. -/
theorem angle_circle (hR : 1 < R) (s : ℝ) : angleCos R s^2 + angleSin R s^2 = 1 := by
  have hp : 0 < R := by linarith
  have hg : 0 < gap R s := Real.sqrt_pos.mpr (gapSq_pos hR)
  rw [angleSin, angleCos, mul_pow, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ R-1)]
  field_simp
  rw [Real.sq_sqrt hp.le, gap, Real.sq_sqrt (gapSq_pos hR).le]
  exact (gap_form hR s).symm

/-- At preparation and readout the squared cosine is exactly `1/N`. -/
theorem angle_endpoints (hR : 1 < R) :
    angleCos R 0 ^ 2 = 1/R ∧ angleCos R 1 ^ 2 = 1/R := by
  have hp : 0 < R := by linarith
  simp [angleCos, gap, gapSq, inv_pow, Real.sq_sqrt hp.le, one_div]

/-- The local prescription rotates the sine and cosine coordinates at
a constant speed. -/
theorem angle_motion (hR : 1 < R) (hσ : HasDerivAt σ (localRate ε R (σ t)) t) :
    HasDerivAt (fun u => angleCos R (σ u))
        (-angularSpeed ε R * angleSin R (σ t)) t ∧
    HasDerivAt (fun u => angleSin R (σ u))
        (angularSpeed ε R * angleCos R (σ t)) t := by
  have hp : 0 < R := by linarith
  have hg : 0 < gap R (σ t) := Real.sqrt_pos.mpr (gapSq_pos hR)
  have hs : gap R (σ t)^2 = gapSq R (σ t) := Real.sq_sqrt (gapSq_pos hR).le
  have hx : HasDerivAt (fun u => angleCos R (σ u))
      (-angularSpeed ε R * angleSin R (σ t)) t := by
    have he := ((gap_rate hR hσ).const_mul (Real.sqrt R)).inv (by positivity)
    simp only [angleCos, one_div, angleSin]
    convert! he using 1
    unfold angularSpeed turnFactor localRate
    rw [← hs]
    field_simp
    rw [Real.sq_sqrt (by linarith : 0 ≤ R-1)]
  refine ⟨hx, ?_⟩
  convert! ((((hσ.const_mul 2).sub_const 1).const_mul (Real.sqrt (R-1))).mul hx) using 1
  unfold angularSpeed turnFactor angleSin localRate
  have h := gap_form hR (σ t)
  field_simp
  linear_combination -(ε * angleCos R (σ t)) * h +
    (ε * angleCos R (σ t) * (2*σ t-1)^2) * Real.sq_sqrt (by linarith : 0 ≤ R-1)

/-- The dimensionless coupling squared at the given speed. -/
theorem scale_sq (hR : 1 < R) (ε : ℝ) :
    rotationScale ε R ^ 2 = 4 * ε^2 * (1-1/R) := by
  have hp : 0 < R := by linarith
  unfold rotationScale angularSpeed turnFactor
  simp only [mul_pow, div_pow, Real.sq_sqrt hp.le, Real.sq_sqrt (by linarith : 0 ≤ R-1)]
  field_simp
  ring

/-- In angular units, the entire physical trajectory has length less than four. -/
theorem total_turn (hε : 0 < ε) (hR : 1 < R) :
    angularSpeed ε R * localAdiabaticTime ε R ≤ 4 := by
  have hp : 0 < R := by linarith
  have hr : 0 < Real.sqrt (R-1) := Real.sqrt_pos.mpr (by linarith)
  have he : angularSpeed ε R * localAdiabaticTime ε R = 2*Real.arctan (Real.sqrt (R-1)) := by
    unfold angularSpeed turnFactor localAdiabaticTime
    field_simp
  rw [he]
  linarith [Real.arctan_lt_pi_div_two (Real.sqrt (R-1)), Real.pi_lt_four]

end Qatlib.Papers.LocAdiabSrch01.MainResults.Search
