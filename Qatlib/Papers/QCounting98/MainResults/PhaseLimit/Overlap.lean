/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.PhaseLimit.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Duality bounds the marked norm by the sine of the accumulated angle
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

/-- Closed-subspace overlap bound for vectors close to opposite subspaces. -/
theorem angular_overlap (G : ClosedSubmodule ℂ E)
    (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {b : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ b) (hu : α+b ≤ pi/2)
    (he : ‖x-G.toSubmodule.starProjection x‖ ≤ sin b)
    (hf : ‖G.toSubmodule.starProjection y‖ ≤ sin α) :
    ‖inner ℂ x y‖ ≤ sin (α+b) := by
  have hq := split_unit G x hx
  obtain ⟨a,ha₀,ha₁,sa,ca⟩ := angle_of_bound (norm_nonneg _) (norm_nonneg _) (split_unit G y hy)
    ha (by linarith) hf
  obtain ⟨c,hc₀,hc₁,sc,cc⟩ := angle_of_bound (norm_nonneg _) (norm_nonneg _)
    ((add_comm _ _).trans hq) hb (by linarith) he
  apply le_trans (split_overlap G x y)
  apply le_trans _ (Real.sin_le_sin_of_le_of_le_pi_div_two (x := a+c)
    (by linarith [Real.pi_pos]) hu (by linarith))
  rw [Real.sin_add, sa, ca, sc, cc]
  exact le_of_eq (by ring)

/-- Testing against the normalized marked component attains its norm. -/
theorem testing (G : ClosedSubmodule ℂ E) (z : E)
    (hz : G.toSubmodule.starProjection z ≠ 0) :
    ∃ g, ‖g‖ = 1 ∧ G.toSubmodule.starProjection g = g ∧
      ‖inner ℂ g z‖ = ‖G.toSubmodule.starProjection z‖ := by
  let P := G.toSubmodule.starProjection
  let c : ℂ := (‖P z‖ : ℂ)⁻¹
  have hp : 0 < ‖P z‖ := norm_pos_iff.mpr hz
  have hc : ‖c‖ = ‖P z‖⁻¹ := by
    rw [show c = (‖P z‖ : ℂ)⁻¹ from rfl, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le]
  have id : P (P z) = P z :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
  have ho : inner ℂ (P z) z = inner ℂ (P z) (P z) := by
    have hh : inner ℂ (P z) (z-P z) = 0 :=
      (Submodule.mem_orthogonal _ _).mp (G.toSubmodule.sub_starProjection_mem_orthogonal z)
        _ (Submodule.starProjection_apply_mem _ _)
    rw [inner_sub_right] at hh
    exact sub_eq_zero.mp hh
  refine ⟨c • P z, ?_, ?_, ?_⟩
  · rw [norm_smul, hc, inv_mul_cancel₀ hp.ne']
  · exact (map_smul P c (P z)).trans (by rw [id])
  · change _ = ‖P z‖
    rw [inner_smul_left, norm_mul, Complex.norm_conj, hc, ho, inner_self_eq_norm_sq_to_K]
    change ‖P z‖⁻¹ * ‖(‖P z‖ : ℂ)^2‖ = _
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hp.le, sq, inv_mul_cancel_left₀ hp.ne']

end Qatlib.Papers.QCounting98.MainResults.PhaseLimit
