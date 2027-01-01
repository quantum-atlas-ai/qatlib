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
# Geometry of the marked and unmarked projections of a unit vector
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

/-- Recover a first-quadrant angle from two nonnegative complementary
lengths, with an explicit upper comparison. -/
theorem angle_of_bound {p q b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hn : p^2 + q^2 = 1) (hb : 0 ≤ b) (hu : b ≤ pi/2) (h : p ≤ sin b) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ b ∧ sin a = p ∧ cos a = q := by
  have he : p ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith, h.trans (Real.sin_le_one _)⟩
  have hs := Real.sin_arcsin he.1 he.2
  have hx : 0 ≤ arcsin p := Real.arcsin_nonneg.mpr hp
  have hy : arcsin p ≤ b :=
    (Real.arcsin_le_iff_le_sin he ⟨by linarith [Real.pi_pos], hu⟩).mpr h
  refine ⟨arcsin p, hx, hy, hs, ?_⟩
  have hc := Real.cos_nonneg_of_mem_Icc
    (show arcsin p ∈ Set.Icc (-(pi/2)) (pi/2) from
      ⟨by linarith [Real.pi_pos], by linarith⟩)
  apply (sq_eq_sq₀ hc hq).mp
  rw [Real.cos_sq', hs]
  linarith

/-- Pythagoras for the two parts of a normalized state. -/
theorem split_unit (G : ClosedSubmodule ℂ E) (v : E) (hv : ‖v‖ = 1) :
    let P := G.toSubmodule.starProjection
    ‖P v‖^2 + ‖v-P v‖^2 = 1 := by
  intro P
  have ho : inner ℂ (P v) (v-P v) = 0 :=
    (Submodule.mem_orthogonal _ _).mp (G.toSubmodule.sub_starProjection_mem_orthogonal v)
      _ (Submodule.starProjection_apply_mem _ _)
  have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  rw [add_sub_cancel, hv] at hh
  simpa only [sq, mul_one] using hh.symm

/-- Split an overlap into its good and bad contributions. -/
theorem split_overlap (G : ClosedSubmodule ℂ E) (x y : E) :
    let P := G.toSubmodule.starProjection
    ‖inner ℂ x y‖ ≤ ‖P x‖ * ‖P y‖ + ‖x-P x‖ * ‖y-P y‖ := by
  intro P
  have ho (v w : E) : inner ℂ (P v) (w-P w) = 0 :=
    (Submodule.mem_orthogonal _ _).mp (G.toSubmodule.sub_starProjection_mem_orthogonal w)
      _ (Submodule.starProjection_apply_mem _ _)
  have h₁ := ho x y
  have h₂ : inner ℂ (x-P x) (P y) = 0 := by
    rw [← inner_conj_symm, ho y x, map_zero]
  have hh : inner ℂ x y = inner ℂ (P x) (P y) + inner ℂ (x-P x) (y-P y) := by
    conv_lhs => rw [← add_sub_cancel (P x) x, ← add_sub_cancel (P y) y]
    rw [inner_add_left, inner_add_right, inner_add_right, h₁, h₂, add_zero, zero_add]
  rw [hh]
  exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))

end Qatlib.Papers.QCounting98.MainResults.PhaseLimit
