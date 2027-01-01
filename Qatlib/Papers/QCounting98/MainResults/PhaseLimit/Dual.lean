/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.PhaseLimit.Angle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A unit marked test vector can move at most twice the initial angle in one step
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

/-- The phase transformation after transport by the preparation. -/
def turn (ψ : E) (φ : ℝ) (x : E) :=
  x + ((phase φ - 1) * inner ℂ ψ x) • ψ

omit [CompleteSpace E] in
theorem turn_norm (ψ : E) (hψ : ‖ψ‖ = 1) (φ : ℝ) (x : E) :
    ‖turn ψ φ x‖ = ‖x‖ := by
  have ho : inner ℂ (inner ℂ ψ x • ψ) (x - inner ℂ ψ x • ψ) = 0 := by
    rw [inner_smul_left, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
    simp
  rw [turn, mul_smul, rotate_norm _ _ ho]

omit [CompleteSpace E] in
/-- The inverse phase transfers from the test to the state. -/
theorem dual (ψ x y : E) (φ : ℝ) :
    inner ℂ (turn ψ (-φ) x) y = inner ℂ x (turn ψ φ y) := by
  have hc : (starRingEnd ℂ) (phase (-φ)) = phase φ := by
    simp [phase, ← Complex.exp_conj]
  rw [turn, turn, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    map_mul, map_sub, hc, map_one, inner_conj_symm]
  ring

/-- A marked test vector acquires an unmarked component of size at most
`sin(2θ)` when the original good amplitude is at most `sin θ` and `θ≤π/4`. -/
theorem test_motion (G : ClosedSubmodule ℂ E) (ψ g : E) (hψ : ‖ψ‖ = 1) (hg : ‖g‖ = 1)
    (hm : G.toSubmodule.starProjection g = g) (ht : 0 ≤ θ) (hu : θ ≤ pi/4)
    (ha : ‖G.toSubmodule.starProjection ψ‖ ≤ sin θ) (φ : ℝ) :
    let y := turn ψ φ g
    ‖y - G.toSubmodule.starProjection y‖ ≤ sin (2*θ) := by
  intro y
  let P := G.toSubmodule.starProjection
  obtain ⟨a,h₀,h₁,hs,hc⟩ := angle_of_bound (norm_nonneg _) (norm_nonneg _)
    (split_unit G ψ hψ) ht (by linarith [Real.pi_pos]) ha
  have hi : ‖inner ℂ ψ g‖ ≤ ‖P ψ‖ := by
    have he := split_overlap G ψ g
    simpa only [hm, hg, sub_self, norm_zero, mul_zero, mul_one, add_zero] using he
  have hb : ‖phase φ-1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [phase_norm, norm_one]; norm_num)
  let c := (phase φ - 1)*inner ℂ ψ g
  have hv : y - P y = c • (ψ - P ψ) := by
    change g + c • ψ - P (g + c • ψ) = _
    have he : P g = g := hm
    rw [map_add, map_smul, he, smul_sub]
    abel
  change ‖y - P y‖ ≤ _
  rw [hv, norm_smul]
  have hcl : ‖c‖ ≤ 2*‖P ψ‖ := by
    unfold c
    rw [norm_mul]
    exact mul_le_mul hb hi (norm_nonneg _) (by norm_num)
  apply le_trans (mul_le_mul_of_nonneg_right hcl (norm_nonneg _))
  have hz := Real.sin_le_sin_of_le_of_le_pi_div_two (x := 2*a) (y := 2*θ)
    (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  rw [Real.sin_two_mul a, hs, hc] at hz
  exact hz

end Qatlib.Papers.QCounting98.MainResults.PhaseLimit
