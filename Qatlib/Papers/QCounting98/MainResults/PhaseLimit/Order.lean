/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.PhaseLimit.Progress
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Every sequence of generalized amplification phases pays the square-root order for certainty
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

/-- A list of phase pairs, with the last pair at the head. Every step
uses exactly one inverse and one forward preparation access. -/
def sequence : List (ℝ × ℝ) → List Instruction
  | [] => [.forward]
  | p :: ps => sequence ps ++ block (phase p.1) (phase p.2)

theorem length (ps : List (ℝ × ℝ)) : calls (sequence ps) = 2*ps.length + 1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [sequence]
    unfold calls at ih ⊢
    simp only [List.countP_append, ih, List.length_cons]
    simp [block]
    omega

/-- Iterations with arbitrary real phase pairs obey the same upper bound
on marked amplitude in terms of the number of preparation calls. -/
theorem amplitude (A : E ≃ₗᵢ[ℂ] E) (e : E) (he : ‖e‖ = 1) (G : ClosedSubmodule ℂ E)
    (ps : List (ℝ × ℝ)) :
    let P := G.toSubmodule.starProjection
    let w := run A e P (sequence ps) e
    ‖w‖ = 1 ∧ ‖P w‖ ≤ calls (sequence ps) * ‖P (A e)‖ := by
  intro P
  induction ps with
  | nil =>
    dsimp only
    rw [length, List.length_nil]
    change ‖A e‖ = 1 ∧ ‖P (A e)‖ ≤ _
    simp [he]
  | cons p ps ih =>
    let v := run A e P (sequence ps) e
    have hv : ‖v‖ = 1 := ih.1
    have hb : ‖P v‖ ≤ calls (sequence ps) * ‖P (A e)‖ := ih.2
    have hw := progress A e he G p.1 p.2 v hv
    have hx : run A e P (sequence (p::ps)) e =
        amplitudeEstimationPhaseIterate A e G p.1 p.2 v := by
      rw [sequence, run, List.foldl_append]
      rfl
    dsimp only
    rw [hx, phase_norm_preserved A e he, length, List.length_cons]
    rw [length] at hb
    refine ⟨hv, le_trans hw ?_⟩
    push_cast at hb ⊢
    linarith

/-- This lower bound applies also when the preparation is modified to
reduce its initial success probability. Thus the two methods on p. 5
attain the optimal asymptotic order within the generalized-iterate model.
No lower bound for algorithms with unrestricted extra access is asserted. -/
theorem necessary (A : E ≃ₗᵢ[ℂ] E) (e : E) (he : ‖e‖ = 1) (G : ClosedSubmodule ℂ E)
    (ps : List (ℝ × ℝ)) {a : ℝ} (ha : ‖G.toSubmodule.starProjection (A e)‖^2 ≤ a)
    (h : ‖G.toSubmodule.starProjection
      (run A e G.toSubmodule.starProjection (sequence ps) e)‖^2 = 1) :
    1 ≤ calls (sequence ps) * Real.sqrt a := by
  have hs := Real.sqrt_le_sqrt ha
  rw [Real.sqrt_sq (norm_nonneg _)] at hs
  have hm := (amplitude A e he G ps).2
  have hv := congrArg Real.sqrt h
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at hv
  exact (hv.symm.trans_le hm).trans
    (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))

end Qatlib.Papers.QCounting98.MainResults.PhaseLimit
