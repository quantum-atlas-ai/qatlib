/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Rough
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A gap in the unrounded counting grid
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Precision

open scoped Classical
open Real (sqrt pi)

open Real (sin)
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open AmplitudeReadoutRefined BHMTTh17

variable {M : ℕ}


/-- Distance to zero in the discrete counter register. -/
def index (z : Fin M) := min z.val (M-z.val)

theorem index_angle (hM : 0 < M) (z : Fin M) :
    let x := pi * index z / (M:ℝ)
    0 ≤ x ∧ x ≤ pi/2 ∧ estimate 1024 z = 1024 * sin x ^ 2 := by
  intro x
  have hn : 0 < (M:ℝ) := by positivity
  have hi : 2*(index z:ℝ) ≤ M := by
    exact_mod_cast (show 2 * index z ≤ M by unfold index; omega)
  refine ⟨by unfold x; positivity,?_,?_⟩
  · unfold x
    apply (div_le_iff₀ hn).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hi Real.pi_pos.le]
  · unfold estimate aeEstimate x index
    rw [Nat.cast_ofNat]
    rcases le_total z.val (M - z.val) with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h,Nat.cast_sub z.isLt.le,
      show pi * ((M:ℝ) - z.val) / M = pi - pi * z.val / M by field_simp,
      Real.sin_pi_sub]

private theorem small (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 0.03123) :
    1024 * sin x ^ 2 < 1 - 1/3072 := by
  have h := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_gt_three])
  have hh := (Real.sin_le hx).trans hu
  nlinarith only [sq_le_sq₀ h (by norm_num : (0:ℝ) ≤ 0.03123) |>.mpr hh]

private theorem large (x : ℝ) (hl : 0.03129 ≤ x) (hu : x ≤ pi/2) :
    1 + 1/3072 < 1024 * sin x ^ 2 := by
  have hb : 0.03128 < sin 0.03129 := by
    linarith only [Real.sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 0.03129)]
  have hs := hb.trans_le
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hu hl)
  nlinarith only [hs]

/-- At N = 1024, t = 1 and ε = 1/1024 neither the literal grid
nor its even successor contains a real estimate within εt/3. -/
theorem grid_gap (hl : 42663 ≤ M) (hu : M ≤ 42664) (z : Fin M) :
    (1:ℝ)/3072 < |estimate 1024 z - 1| := by
  obtain ⟨hx,hy,he⟩ := index_angle (by omega : 0 < M) z
  have hm : (42663:ℝ) ≤ M := by exact_mod_cast hl
  have hn : (M:ℝ) ≤ 42664 := by exact_mod_cast hu
  rw [he,lt_abs]
  rcases le_or_gt (index z) 424 with h|h
  · right
    have hi : (index z:ℝ) ≤ 424 := by exact_mod_cast h
    have hu' : pi * (index z:ℝ) / M ≤ 0.03123 := by
      apply (div_le_iff₀ (by linarith : 0 < (M:ℝ))).mpr
      linarith only [hm,mul_le_mul_of_nonneg_left hi Real.pi_pos.le,Real.pi_lt_d6]
    linarith only [small _ hx hu']
  · left
    have hi : (425:ℝ) ≤ index z := by exact_mod_cast (show 425 ≤ index z by omega)
    have hl' : 0.03129 ≤ pi * (index z:ℝ) / M := by
      apply (le_div_iff₀ (by linarith : 0 < (M:ℝ))).mpr
      linarith only [hn,mul_le_mul_of_nonneg_left hi Real.pi_pos.le,Real.pi_gt_d6]
    linarith only [large _ hl' hy]

end Qatlib.Papers.AmpEstBrass00.MainResults.Precision
