/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DiscreteClock22.MainResults.ClockFourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Low-frequency cutoff of the clock generator

The cutoff in [DiscreteClock22], Eq. (95) retains both positive and negative
cyclic frequencies through distance `J` from zero. The eigenvalue bound
depends on the physical period and cutoff.
-/

set_option autoImplicit false

open Qatlib.Concepts.QuditTeleport.TeleportCore

namespace Qatlib.Papers.DiscreteClock22.MainResults

variable {N : ℕ} [NeZero N]

/-- The frequency weight retained by the low-frequency clock generator. -/
noncomputable def clockCutoff (J : ℕ) (δ : ℝ) (k : ZMod N) : ℝ :=
  if min k.val (N - k.val) ≤ J then clockFreq δ k else 0

/-- Apply the truncated generator by decoding the clock register, multiplying
by the truncated diagonal, and encoding the register again. -/
noncomputable def clockTrunc (J : ℕ) (δ : ℝ) (u : ZMod N → ℂ) : ZMod N → ℂ :=
  zmodQFTInv (fun k => (clockCutoff J δ k : ℂ) * zmodQFT u k)

/-- The retained weights in Eq. (95) of [DiscreteClock22] have absolute value
at most `2πJ/T` when the clock step is `T/N`. -/
theorem cutoff_bound (J : ℕ) (k : ZMod N) {T : ℝ} (hT : 0 < T) :
    |clockCutoff J (T / (N : ℝ)) k| ≤ 2 * Real.pi * (J : ℝ) / T := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hstep : 0 < T / (N : ℝ) := div_pos hT hn
  have hcoef (n : ℕ) (hnJ : n ≤ J) :
      |Real.sin (2 * Real.pi * (n : ℝ) / (N : ℝ))| / (T / (N : ℝ)) ≤
        2 * Real.pi * (J : ℝ) / T := by
    calc
      _ ≤ |2 * Real.pi * (n : ℝ) / (N : ℝ)| / (T / (N : ℝ)) :=
        div_le_div_of_nonneg_right Real.abs_sin_le_abs hstep.le
      _ = 2 * Real.pi * (n : ℝ) / T := by
        rw [abs_of_nonneg (by positivity)]
        field_simp
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hT.le
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hnJ) (by positivity)
  unfold clockCutoff
  split
  · rename_i hk
    rw [clockFreq, abs_div, abs_of_pos hstep]
    rcases min_le_iff.mp hk with hpos | hneg
    · exact hcoef k.val hpos
    · have hangle : 2 * Real.pi * ((N - k.val : ℕ) : ℝ) / (N : ℝ) =
          2 * Real.pi - 2 * Real.pi * (k.val : ℝ) / (N : ℝ) := by
        rw [Nat.cast_sub (ZMod.val_lt k).le]
        field_simp
      have hsin : Real.sin (2 * Real.pi * ((N - k.val : ℕ) : ℝ) / (N : ℝ)) =
          -Real.sin (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) := by
        rw [hangle, Real.sin_two_pi_sub]
      simpa only [hsin, abs_neg] using hcoef (N - k.val) hneg
  · rw [abs_zero]
    positivity

end Qatlib.Papers.DiscreteClock22.MainResults
