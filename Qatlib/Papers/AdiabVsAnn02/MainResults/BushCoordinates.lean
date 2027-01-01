/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Coordinates for the global minima of Eq. (45)

The critical point in Figure 8 of arXiv:quant-ph/0201031v1 concerns
the effective potential. We reduce that two-angle function to a
quadratic form on three half-angle products. The reduction is valid
also when one of the half-angle sines vanishes.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Bifurcation

open Real

/-- Product of the two cosine amplitudes. -/
def pair (α θ : ℝ) := cos (α/2) * cos (θ/2)

/-- Product of the two sine amplitudes. -/
def base (α θ : ℝ) := sin (α/2) * sin (θ/2)

/-- The sum of the two mixed products. -/
def cross (α θ : ℝ) := cos (α/2)*sin (θ/2) + sin (α/2)*cos (θ/2)

/-- The three coordinates lie on a unit cylinder. -/
theorem circle (α θ : ℝ) :
    (pair α θ - base α θ)^2 + cross α θ ^ 2 = 1 := by
  rw [pair,base,cross,← cos_add,add_comm (cos (α/2) * sin (θ/2)),← sin_add]
  exact cos_sq_add_sin_sq _

/-- The discriminant of the two cotangent coordinates is nonnegative. -/
theorem feasible (α θ : ℝ) :
    0 ≤ cross α θ ^ 2 - 4 * pair α θ * base α θ := by
  unfold cross pair base
  convert sq_nonneg (cos (α/2)*sin (θ/2) - sin (α/2)*cos (θ/2)) using 1
  ring

private theorem sin_sum (α θ : ℝ) :
    2 * cross α θ * (pair α θ + base α θ) = sin α + sin θ := by
  have ha := sin_two_mul (α/2)
  have hb := sin_two_mul (θ/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at ha hb
  rw [cross,pair,base,ha,hb]
  calc
    _ = 2*sin (α/2)*cos (α/2) * (cos (θ/2)^2 + sin (θ/2)^2) +
        2*sin (θ/2)*cos (θ/2) * (cos (α/2)^2 + sin (α/2)^2) := by ring
    _ = _ := by rw [cos_sq_add_sin_sq,cos_sq_add_sin_sq,mul_one,mul_one]

/-- The energy difference after removing the common factor 2(1−s). -/
def residual (r t P X S : ℝ) :=
  r*((P-X)^2+S^2) - S*(P+X) + t*P^2

/-- A lower bound for the physical potential is equivalent to a
nonnegative quadratic residual. -/
theorem reduction {s : ℝ} (hs : s < 1) (α θ r : ℝ) :
    bushPotential α θ s - 2*(1-s)*(1-r) =
      2*(1-s) * residual r (s/(1-s)) (pair α θ) (base α θ) (cross α θ) := by
  have he : 1-s ≠ 0 := (sub_pos.mpr hs).ne'
  rw [residual,circle,bushPotential,← sub_add_eq_sub_sub]
  rw [← sin_sum]
  unfold pair
  field_simp
  ring

/-- A nonnegative cotangent x corresponds to one angle in [0,π]. -/
def angle (x : ℝ) := π - 2*arctan x

/-- The angle has the requested ratio even for x=0. -/
theorem angle_ratio (x : ℝ) : cos (angle x/2) = x * sin (angle x/2) := by
  rw [show angle x/2 = π/2-arctan x by unfold angle; ring,cos_pi_div_two_sub,sin_pi_div_two_sub]
  have h := tan_arctan x
  rw [tan_eq_sin_div_cos,div_eq_iff (cos_arctan_pos x).ne'] at h
  exact h

/-- The canonical angle lies in the physical sector. -/
theorem angle_range {x : ℝ} (hx : 0 ≤ x) : angle x ∈ Set.Icc (0:ℝ) π := by
  unfold angle
  exact ⟨by linarith [arctan_lt_pi_div_two x],by linarith [arctan_nonneg.mpr hx]⟩

/-- On the physical sector a specified cotangent determines the angle. -/
theorem angle_unique {α x : ℝ} (h : α ∈ Set.Icc (0:ℝ) π)
    (hx : cos (α/2) = x*sin (α/2)) : α = angle x := by
  have hn : α ≠ 0 := by rintro rfl; simp at hx
  have h₁ : -(π/2) < π/2-α/2 := by linarith [h.2,pi_pos]
  have h₂ : π/2-α/2 < π/2 := by linarith [lt_of_le_of_ne h.1 (Ne.symm hn)]
  have h₃ : sin (α/2) ≠ 0 := by
    intro he
    rw [he,mul_zero] at hx
    have hl := sin_sq_add_cos_sq (α/2)
    norm_num [he,hx] at hl
  have ht : tan (π/2-α/2) = x := by
    rw [tan_eq_sin_div_cos,sin_pi_div_two_sub,cos_pi_div_two_sub,div_eq_iff h₃]
    exact hx
  have ha := arctan_tan h₁ h₂
  rw [ht] at ha
  unfold angle
  linarith

end Qatlib.Papers.AdiabVsAnn02.MainResults.Bifurcation
