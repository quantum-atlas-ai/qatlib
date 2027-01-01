/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.PhaseLimit.Step
public import Qatlib.Papers.QCounting98.MainResults.PhaseLimit.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact number of phase pairs needed for certain success
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.PhaseLimit

open Real (pi sin cos)
open Qatlib.Papers.AmpEstBrass00.MainResults.Phases

variable {θ α φ ϕ : ℝ}

open Qatlib.Concepts.AmplitudeCore.AmplifyCore
open AmplitudeAmplificationCore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Qatlib.Papers.QCounting98.MainResults.Certainty
open Real (arcsin)

/-- Before the first maximum, the ordinary Grover schedule gives an upper
bound on the marked amplitude for every list of generalized phase pairs. -/
theorem prefix_upper (A : E ≃ₗᵢ[ℂ] E) (e : E) (he : ‖e‖ = 1)
    (G : ClosedSubmodule ℂ E) (ht : 0 ≤ θ)
    (ha : ‖G.toSubmodule.starProjection (A e)‖ ≤ sin θ) (ps : List (ℝ × ℝ))
    (hu : startAngle θ ps.length ≤ pi/2) :
    let P := G.toSubmodule.starProjection
    ‖P (run A e P (sequence ps) e)‖ ≤ sin (startAngle θ ps.length) := by
  intro P
  induction ps with
  | nil =>
    have h : startAngle θ ([] : List (ℝ × ℝ)).length = θ := by simp [startAngle]
    rw [h]
    exact ha
  | cons p ps ih =>
    have hh : startAngle θ (p::ps).length = startAngle θ ps.length + 2*θ := by
      simp only [startAngle, List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    rw [hh] at hu ⊢
    let v := run A e P (sequence ps) e
    have hv : ‖v‖ = 1 := (amplitude A e he G ps).1
    have hw : run A e P (sequence (p::ps)) e =
        amplitudeEstimationPhaseIterate A e G p.1 p.2 v := by
      rw [sequence, run, List.foldl_append]
      rfl
    rw [hw]
    exact step_upper A e he G v hv ht (by unfold startAngle; positivity) hu ha
      (ih (by linarith)) p.1 p.2

/-- The printed ceiling is necessary for all schedules of generalized
iterations, including those starting at a reduced good amplitude. -/
theorem minimum (A : E ≃ₗᵢ[ℂ] E) (e : E) (he : ‖e‖ = 1) (G : ClosedSubmodule ℂ E)
    (ht : 0 < θ) (hu : θ < pi/2) (ha : ‖G.toSubmodule.starProjection (A e)‖^2 ≤ sin θ^2)
    (ps : List (ℝ × ℝ))
    (hs : ‖G.toSubmodule.starProjection
      (run A e G.toSubmodule.starProjection (sequence ps) e)‖^2 = 1) :
    ⌈ideal θ⌉₊ ≤ ps.length ∧ 2 * ⌈ideal θ⌉₊ + 1 ≤ calls (sequence ps) := by
  suffices h : ⌈ideal θ⌉₊ ≤ ps.length from ⟨h, by rw [length]; omega⟩
  by_contra! h
  have hm := Nat.lt_ceil.mp h
  have hl : startAngle θ ps.length < pi/2 := by
    unfold startAngle
    linarith only [ideal_eq ht, mul_lt_mul_of_pos_right hm ht]
  have hq := Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos])
  have ha' := (sq_le_sq₀ (norm_nonneg _) hq.le).mp ha
  have hh := prefix_upper A e he G ht.le ha' ps hl.le
  have hp : 0 < startAngle θ ps.length := by unfold startAngle; positivity
  have hx := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (show -(pi/2) ≤ startAngle θ ps.length by linarith [Real.pi_pos]) le_rfl hl
  rw [Real.sin_pi_div_two] at hx
  have hv := congrArg Real.sqrt hs
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at hv
  exact (hh.trans_lt hx).ne hv

end Qatlib.Papers.QCounting98.MainResults.PhaseLimit
