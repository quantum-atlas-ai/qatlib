/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushResize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fourth-order alignment of the gradient scales

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}

/-- A strictly positive rescaled radius. -/
theorem ratio_positive (n : ℕ) : 0 < spanRatio n := mul_pos (radius_pos _) (mesh_pos _)

/-- The radius is rounded upward. -/
theorem ratio_floor (n : ℕ) : 2*width ≤ spanRatio n := by
  have hh := width_pos
  apply (sq_le_sq₀ (by positivity) (ratio_positive _).le).mp
  rw [ratio_sq]
  exact (rounding n).1

/-- The scaled radius itself also has fourth-order accuracy. -/
theorem radius_rate : Rate 4 (fun n => spanRatio n-2*width) := by
  have hh := width_pos
  refine (ratio_square_rate.right (2*width)⁻¹).le (Eventually.of_forall fun n => ?_)
  rw [abs_of_nonneg (sub_nonneg.mpr (ratio_floor n))]
  refine le_trans ?_ (le_abs_self _)
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < 2*width)]
  linarith only [mul_nonneg (sub_nonneg.mpr (ratio_floor n)) (ratio_positive n).le]

/-- An ordinary limit for use in nonsingular denominators. -/
theorem radius_limit : Tendsto spanRatio atTop (𝓝 (2*width)) := by
  have ht := (radius_rate.zero (by decide)).add_const (2*width)
  rw [zero_add] at ht
  exact ht.congr' (Eventually.of_forall fun _ => sub_add_cancel _ _)

/-- Exact relationship of the mesh ratio to the scaled radius. -/
theorem stepRatio_eq (n : ℕ) : stepRatio n = 2*width/spanRatio n := by
  rw [stepRatio,spacing,div_div,spanRatio]

/-- At all sizes the larger spin has the finer mesh. -/
theorem stepRatio_range (n : ℕ) : stepRatio n ∈ Set.Ioc (0:ℝ) 1 := by
  rw [stepRatio_eq]
  exact ⟨div_pos (mul_pos zero_lt_two width_pos) (ratio_positive _),
    (div_le_one (ratio_positive n)).mpr (ratio_floor n)⟩

/-- The relative mismatch is fourth order. -/
theorem step_rate : Rate 4 (fun n => stepRatio n-1) := by
  have hh := width_pos
  refine ((radius_rate.left (-1)).div radius_limit (by positivity)).congr ?_
  filter_upwards with n
  rw [stepRatio_eq]
  have hp := ratio_positive n
  field_simp
  ring

/-- The actual auxiliary step is the physical mesh times this ratio. -/
theorem matched (n : ℕ) : spacing (long n) width = stepRatio n*Oscillator.mesh n := by
  rw [stepRatio,div_mul_cancel₀ _ (mesh_pos _).ne']

/-- The absolute mesh mismatch is sixth order. -/
theorem mesh_rate : Rate 6 (fun n => spacing (long n) width-Oscillator.mesh n) := by
  refine (step_rate.mul (power_rate 2)).congr ?_
  exact Eventually.of_forall fun n => by rw [matched,Oscillator.mesh];ring

/-- A useful comparison on both ends. -/
theorem matched_le (n : ℕ) : spacing (long n) width ≤ Oscillator.mesh n := by
  rw [matched]
  exact mul_le_of_le_one_left (mesh_pos n).le (stepRatio_range _).2

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
