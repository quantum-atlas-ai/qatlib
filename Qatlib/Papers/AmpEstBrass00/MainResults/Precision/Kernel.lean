/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Precision.Pilot
public import Qatlib.Papers.AmpEstBrass00.MainResults.Fourier.Grid
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# High probability for a count extremely close to a Fourier bin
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
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Papers.AmpEstBrass00.OffGridQPE
variable {M : ℕ}


theorem dist_formula (x y : ℝ) (n : ℤ) (d : ℝ)
    (h : |x - y - (n:ℝ)| = d) (hd : d < 1/2) :
    phaseDistance x y = d := by
  have hc : -(1/2:ℝ) < x-y-(n:ℝ) ∧ x-y-(n:ℝ) < 1/2 :=
    abs_lt.mp (h.trans_lt hd)
  have hf : ⌊x-y+1/2⌋ = n := by
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  rw [phaseDistance,hf,h]

private theorem lower_sine (x : ℝ) (hx : 0 < x) (hu : x ≤ 1/20) :
    0.999*x ≤ sin x := by
  have h₂ : x^2 ≤ (1/20:ℝ)^2 := by
    exact pow_le_pow_left₀ hx.le hu _
  have h₃ := mul_le_mul_of_nonneg_left h₂ hx.le
  linarith only [hx,h₃,Real.sin_ge_sub_cube hx.le]

theorem central_label (hM : 0 < M) (ω : ℝ) (j : Fin M) {d : ℝ}
    (h : phaseDistance ω ((j.val:ℝ)/M) = d)
    (hp : 0 < d) (hu : (M:ℝ)*d*pi ≤ 1/20) :
    99/100 ≤ ‖qpeKernel M ω j‖^2 := by
  have ht : d*pi ≤ 1/20 := by
    have hh : (1:ℝ) ≤ M := by exact_mod_cast hM
    nlinarith only [hu,mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ d*pi)]
  have hs := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < d*pi)
    (by linarith only [ht,Real.pi_gt_three])
  have he : 0 < phaseDistance ω ((j.val:ℝ)/M) := h.symm ▸ hp
  rw [offgrid_phase_mass_formula M ω hM j he,h]
  apply (le_div_iff₀ (by positivity)).mpr
  have hx : 0 < (M:ℝ)*d*pi := by positivity
  have hl := lower_sine _ hx hu
  have hh : (M:ℝ)*sin (d*pi) ≤ (M:ℝ)*d*pi := by
    rw [mul_assoc (M:ℝ)]
    exact mul_le_mul_of_nonneg_left (Real.sin_le (by positivity)) (by positivity)
  have h₁ := pow_le_pow_left₀ (by positivity) hl 2
  have h₂ := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow (M:ℝ) (sin _)] at h₂
  nlinarith only [h₁,h₂,sq_nonneg ((M:ℝ)*d*pi)]

end Qatlib.Papers.AmpEstBrass00.MainResults.Precision
