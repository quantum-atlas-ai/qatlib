/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Optimization.Variational.GradientOracle.ReadoutWindow.FiniteFourierPeak
import Mathlib.Tactic

/-!
# Phase-estimation peak in the first printing

[KayeLaflammeMosca2007], Lemmas 7.1.2–3, printed p. 119. The nonzero sine quotient
has the advertised lower bound on the nearest-grid angular window in the
authors' February 2008 erratum. At an exactly representable phase the finite
Fourier amplitude supplies the value missing from the quotient.
-/

@[expose] public section

namespace Qatlib.Papers.KayeLafMos07

open Qatlib.Concepts.GradientOracle.ReadoutWindow

/-- In the first printing's window, two phase terms can cancel completely. -/
theorem printed_window_fails :
    |Real.pi / 2| ≤ Real.pi / 2 ∧
    (Real.sin (2 * (Real.pi / 2)) / (2 * Real.sin (Real.pi / 2))) ^ 2 <
      4 / Real.pi ^ 2 := by
  rw [abs_of_pos (by positivity : 0 < Real.pi / 2)]
  constructor
  · exact le_rfl
  · rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi, zero_div, zero_pow (by decide)]
    positivity

/-- On the corrected window, the squared sine quotient is at least 4/π² at
every nonzero angle, including the boundary ties. -/
theorem corrected_sine_window {M : ℕ} (hM : 1 ≤ M) {θ : ℝ} (hθ : θ ≠ 0)
    (hwin : |θ| ≤ Real.pi / (2 * M)) :
    4 / Real.pi ^ 2 ≤ (Real.sin (M * θ) / (M * Real.sin θ)) ^ 2 := by
  have hpos : (0 : ℝ) < M := by exact_mod_cast hM
  let y : ℝ := M * θ / Real.pi
  have hy : y ≠ 0 := div_ne_zero (mul_ne_zero hpos.ne' hθ) Real.pi_ne_zero
  have hyw : |y| ≤ 1 / 2 := by
    dsimp [y]
    rw [abs_div, abs_mul, abs_of_pos hpos, abs_of_pos Real.pi_pos]
    have hw := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mp hwin
    apply (div_le_iff₀ Real.pi_pos).mpr
    nlinarith
  have h := prob_ge_four_div_pi_sq M y hM hy hyw
  rw [fourierAmp_norm_eq M y hM hy hyw] at h
  have hyM : Real.pi * y = M * θ := by dsimp [y]; field_simp
  rw [hyM, mul_div_cancel_left₀ _ hpos.ne'] at h
  have hden : (M : ℝ) * |Real.sin θ| = |(M : ℝ) * Real.sin θ| := by
    rw [abs_mul, abs_of_pos hpos]
  rwa [hden, ← abs_div, sq_abs] at h

/-- The exactly matching outcome has probability one for any positive grid
size, supplying the removable singularity of the printed quotient. -/
theorem exact_grid_peak {M : ℕ} (hM : 1 ≤ M) : ‖fourierAmp M 0‖ ^ 2 = 1 := by
  simp [fourierAmp_zero M hM]

end Qatlib.Papers.KayeLafMos07
