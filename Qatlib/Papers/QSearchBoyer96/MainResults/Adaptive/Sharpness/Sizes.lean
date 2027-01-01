/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Sharpness.Angles
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Actual power-of-two sizes in the two-pass counterexample
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Sharpness

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend

/-- A request strictly above the preceding power selects the next one. -/
theorem in_bin {x : ℝ} {j : ℕ} (h₁ : (2:ℝ)^j < x) (h₂ : x ≤ (2:ℝ)^(j+1)) :
    dyadic x = 2^(j+1) := by
  have hl : 2 ≤ 2^(j+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j+1 by omega)
  refine le_antisymm (least hl (by exact_mod_cast h₂)) ?_
  obtain ⟨i,hi⟩ := shape x
  have hu := covers x
  rw [hi,Nat.cast_pow,Nat.cast_ofNat] at hu
  rw [hi]
  apply Nat.pow_le_pow_right (by decide)
  by_contra! h
  exact not_lt_of_ge (hu.trans (pow_le_pow_right₀ (by norm_num) (by omega : i ≤ j))) h₁

/-- The initial register uses exactly fourteen qubits. -/
theorem first_eq : first 1331133 14 = 16384 := by
  change dyadic (14 * sqrt (1331133:ℝ)) = 2^(13+1)
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (1331133:ℝ))
  have hp := Real.sqrt_nonneg (1331133:ℝ)
  apply in_bin <;> norm_num <;> nlinarith

/-- The observed bin 36 forces seventeen qubits in the second pass. -/
theorem second_eq (z : Fin (first 1331133 14)) (hz : z.val = 36) :
    nextSize 1331133 14 z = 131072 := by
  have he : estimate 1331133 z = 1331133 * Real.sin (pi*36/16384)^2 := by
    rw [estimate,aeEstimate,hz,first_eq]
    norm_num
  rw [nextSize,he]
  norm_num only [Nat.cast_ofNat]
  have hr : sqrt (1331133 * Real.sin (pi*36/16384)^2 * 1331133) =
      1331133 * Real.sin (pi*36/16384) := by
    rw [show 1331133 * Real.sin (pi*36/16384)^2 * 1331133 =
      (1331133 * Real.sin (pi*36/16384))^2 by ring, Real.sqrt_sq]
    linarith only [first_sine.1]
  rw [hr]
  apply in_bin (j := 16)
  · norm_num;linarith only [first_sine.1]
  · norm_num;linarith only [first_sine.2]

/-- The second observation gives an error strictly above the simplified
formula, already at the stated integer cutoff. -/
theorem underestimate {P : ℕ} (hP : P = 131072) (w : Fin P) (hw : w.val = 295) :
    estimate 1331133 w < 67 - 0.45 := by
  rw [estimate,aeEstimate,hw,hP]
  norm_num only [Nat.cast_ofNat]
  nlinarith only [last_sine.1,last_sine.2]

end Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Sharpness
