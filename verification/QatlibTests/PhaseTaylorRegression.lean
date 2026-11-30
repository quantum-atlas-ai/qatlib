/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.PhaseGeometry.PhaseTaylor
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PhaseGeometry.PhaseTaylor

example (s t : ℝ) : ‖phase t - phase s‖ ≤ |t - s| := chord_le_arc s t

example (s : ℝ) :
    ‖phase (s + 2) - phase s - (2 : ℝ) • (phase s * Complex.I)‖ ≤ 2 := by
  have h := norm_phase_taylor s 2
  norm_num at h
  exact h

example (w : ℂ) (s t : ℝ) (h : weightedSum {()} 0 (fun _ => w) (fun _ => s + t) = 0) :
    ‖weightedSum {()} 0 (fun _ => w) (fun _ => s) + t • tangent (fun _ => w) (fun _ => s) ()‖ ≤
      ‖w‖ * (t ^ 2 / 2) := by
  simpa [remainderBudget] using
    residual_le_of_zero {()} 0 (fun _ => w) (fun _ => s) (fun _ => t) h

example : ∃ t : ℝ, (-1 : ℂ) = phase t ∧ |t| ≤ Real.pi := by
  obtain ⟨t, h, ht, _⟩ := exists_arc_correction 1 (-1) 1 zero_lt_one (by simp) (by simp)
  exact ⟨t, by simpa using h, ht⟩
