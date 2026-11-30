/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.LatticeSubexp22.MainResults.PhaseClock

/-! Strict consumers for a three-step clock with nonzero eigenvalue mismatch. -/

set_option warningAsError true

open Qatlib.Papers.LatticeSubexp22.MainResults
open Qatlib.Papers.LatticeSubexp22.MainResults

namespace QatlibTests.LatticeSubexp22PhaseClock

/-- The identity with trial eigenvalue −1 has residual two on the scalar state 1. -/
private theorem id_residual :
    IsApproximateEigenvector (LinearIsometry.id : ℂ →ₗᵢ[ℂ] ℂ) 1 (-1) 2 := by
  change ‖(1 : ℂ) - (-1) * 1‖ ≤ 2
  rw [show (1 : ℂ) - (-1) * 1 = 2 by norm_num, Complex.norm_ofNat]

example : ‖(((LinearIsometry.id : ℂ →ₗᵢ[ℂ] ℂ) : ℂ → ℂ)^[3]) 1 - (-1 : ℂ) ^ 3 • 1‖ ≤ 6 := by
  have h := eigenvector_iterate_error (LinearIsometry.id : ℂ →ₗᵢ[ℂ] ℂ) 1
    (by simp : ‖(-1 : ℂ)‖ = 1) id_residual 3
  simpa only [Nat.cast_ofNat, show (3 : ℝ) * 2 = 6 by norm_num] using h

example : phaseStateNorm 3
      (fun k => (((LinearIsometry.id : ℂ →ₗᵢ[ℂ] ℂ) : ℂ → ℂ)^[k.val]) 1 - (-1 : ℂ) ^ k.val • 1) /
    Real.sqrt 3 ≤ 6 / Real.sqrt 3 := by
  have h := normalized_phase_clock_error (LinearIsometry.id : ℂ →ₗᵢ[ℂ] ℂ) 1
    (by simp : ‖(-1 : ℂ)‖ = 1) id_residual (T := 3) (by decide)
  simpa only [Nat.cast_ofNat, show (3 : ℝ) * 2 = 6 by norm_num] using h

end QatlibTests.LatticeSubexp22PhaseClock
