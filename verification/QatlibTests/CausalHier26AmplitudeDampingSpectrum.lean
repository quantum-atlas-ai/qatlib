/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.CausalHier26.MiscHierarchy.FixedOrder.AmplitudeDampingSpectrum

/-!
# Amplitude-damping spectral regression

At damping strength three quarters the survival amplitude is one half.
The tests exercise the spectral maximum, the quartic, and both strict
bounds on the variational optimum through the public module interface.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.CausalHier26.MiscHierarchy.Model
open Qatlib.Papers.CausalHier26.MiscHierarchy.FixedOrder

/-- The survival amplitude at the interior damping parameter used in the tests. -/
private theorem survival_three_quarters : s (3 / 4) = 1 / 2 := by
  unfold s
  rw [show (1 : ℝ) - 3 / 4 = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (show (0 : ℝ) ≤ 1 / 2 by norm_num)]

example : IsGreatest (spectrum ℝ (Hmat (3 / 4))) (maxF (3 / 4)) :=
  max_f_is_greatest_spectrum (by norm_num) (by norm_num)

example : pEps (3 / 4) (maxF (3 / 4)) = 0 :=
  (max_f_is_greatest_quartic_root (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)).1

example : (Matrix.scalar (Fin 4) (1 / 2) - Hmat (3 / 4)).det = -(9 / 256 : ℝ) := by
  rw [det_amplitude_damping_charmatrix]
  norm_num [pEps, survival_three_quarters]

example : (1 / 2 : ℝ) < maxF (3 / 4) ∧ maxF (3 / 4) < muGenClosed (3 / 4) := by
  refine ⟨?_, max_f_lt_general_process_coherence (by norm_num) (by norm_num)⟩
  rw [← survival_three_quarters]
  exact survival_lt_max_f (by norm_num) (by norm_num)
