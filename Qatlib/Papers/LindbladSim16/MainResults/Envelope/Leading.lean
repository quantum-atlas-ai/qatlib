/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Decomposition.Timing
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Leading coefficient of the accumulated tuned defect
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Envelope

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {D m q r : ℕ} {t : ℝ} {ρ : Operator D}

variable (L : Lists D m q)

theorem scaled_length (hS : 0 < L.scale) (hr : 0 < r) :
    Real.log 2 ≤ r * (L.duration r * L.scale) ∧ r * (L.duration r * L.scale) ≤ 3/2 := by
  have hp := (L.duration_pos hS hr).le
  have ha := sub_nonneg.mp (L.duration_error hS hr).1
  rw [div_le_iff₀ (by positivity),mul_comm _ (r:ℝ)] at ha
  exact ⟨ha,L.length_bound hp (by rw [L.duration_eq hS hr,Tuning.target_pow hr])⟩

/-- Eq. (80) for the linear part of the Gram estimate, using the
actual positive solution to Eq. (68). -/
theorem leading (hS : 0 < L.scale) (hr : 0 < r) :
    let x := L.duration r * L.scale
    0 ≤ r*x^2 - (Real.log 2)^2 / r ∧
    r*x^2 - (Real.log 2)^2 / r ≤ 20 / (r:ℝ)^2 := by
  intro x
  have h : 0 < (r:ℝ) := by positivity
  have hl := (Real.log_pos one_lt_two).le
  have hu : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos zero_lt_two]
  have hs : Real.log 2 ≤ r*x ∧ r*x ≤ 3/2 := scaled_length L hS hr
  have ht : 0 ≤ x := mul_nonneg (L.duration_pos hS hr).le hS.le
  have ha : 0 ≤ x-Real.log 2/r ∧ x-Real.log 2/r ≤ 8*(Real.log 2/r)^2 :=
    L.duration_error hS hr
  have hb : 8*(Real.log 2/r)^2 ≤ 8*(1/(r:ℝ))^2 := by
    gcongr
  have he : r*x^2 - (Real.log 2)^2 / r =
      (x-Real.log 2/r)*(r*x+Real.log 2) := by field_simp; ring
  rw [he]
  refine ⟨mul_nonneg ha.1 (by positivity),?_⟩
  refine (mul_le_mul (ha.2.trans hb) (show r*x+Real.log 2 ≤ 5/2 by
    linarith only [hs.2,hu]) (by positivity) (by positivity)).trans_eq ?_
  ring

end Qatlib.Papers.LindbladSim16.MainResults.Envelope
