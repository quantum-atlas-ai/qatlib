/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Phases.Equation
public import Qatlib.Concepts.Search.Amplitude.AmplitudeCore.AmplifyCore.Lemma5Quan
public import Qatlib.Concepts.Search.Amplitude.AmplitudeCore.AmplifyCore.Theorem2QuadraticSpeedupQuan
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The phase-adjusted step preserves the norm and linear combinations
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Phases

open scoped Classical
open Real (sqrt pi)

open Real (sin cos)
open Qatlib.Concepts.AmplitudeCore.AmplifyCore
open AmplitudeAmplificationCore

variable {θ α φ ϕ : ℝ} {m : ℕ}


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {S : Set ℤ}

omit [CompleteSpace E] in
theorem rotate_norm (x y : E) (h : inner ℂ y (x-y) = 0) (φ : ℝ) :
    ‖x + (phase φ - 1) • y‖ = ‖x‖ := by
  have hz : inner ℂ (phase φ • y) (x-y) = 0 := by rw [inner_smul_left,h,mul_zero]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hr := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y (x-y) h
  rw [add_sub_cancel] at hr
  rw [show x + (phase φ - 1) • y = phase φ • y + (x-y) by module,
    sq,sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hz,norm_smul,
    phase_norm,one_mul,hr]

theorem phase_norm_preserved (A : E ≃ₗᵢ[ℂ] E) (e : E) (he : ‖e‖ = 1)
    (G : ClosedSubmodule ℂ E) (φ ϕ : ℝ) (v : E) :
    ‖amplitudeEstimationPhaseIterate A e G φ ϕ v‖ = ‖v‖ := by
  let y := G.toSubmodule.starProjection v
  have hy : inner ℂ y (v-y) = 0 :=
    (Submodule.mem_orthogonal _ _).mp
      (G.toSubmodule.sub_starProjection_mem_orthogonal v) y
      (G.toSubmodule.starProjection_apply_mem v)
  let x := A.symm (v + (phase ϕ - 1) • y)
  have hx : inner ℂ (inner ℂ e x • e) (x - inner ℂ e x • e) = 0 := by
    rw [inner_smul_left,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,he]
    simp
  change ‖-(A (x + ((phase φ - 1)*inner ℂ e x) • e))‖ = _
  rw [norm_neg,LinearIsometryEquiv.norm_map,mul_smul,rotate_norm _ _ hx]
  exact (A.symm.norm_map _).trans (rotate_norm v y hy ϕ)

theorem phase_linear (A : E ≃ₗᵢ[ℂ] E) (e : E) (G : ClosedSubmodule ℂ E)
    (φ ϕ : ℝ) (x y : E) (a b : ℂ) :
    let Q := amplitudeEstimationPhaseIterate A e G φ ϕ
    Q (a • x + b • y) = a • Q x + b • Q y := by
  simp only [amplitudeEstimationPhaseIterate,map_add,map_smul,inner_add_right,inner_smul_right]
  module

theorem choose_phases (hp : 0 < θ) (hu : θ < pi/2)
    (h : (⌊ideal θ⌋₊:ℝ) ≠ ideal θ) :
    let α := startAngle θ ⌊ideal θ⌋₊
    ∃ φ ϕ : ℝ, 0 < φ ∧ φ < 2*pi ∧ 0 ≤ ϕ ∧ ϕ < 2*pi ∧
      denominator θ φ ≠ 0 ∧ cancel θ α φ ϕ := by
  intro α
  obtain ⟨ha,hb,hc⟩ := at_floor hp hu h
  obtain ⟨hz,hm⟩ := final_margin hp hu ha hb hc
  have hs := Real.sin_pos_of_pos_of_lt_pi (x:=2*θ) (by positivity) (by linarith only [hu])
  have hx : ‖((cos α / sin α:ℝ):ℂ)‖ * |cos (2*θ)| ≤ sin (2*θ) := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz]
    exact hm.le
  obtain ⟨φ,ϕ,h₁,h₂,h₃,h₄,hd,he⟩ := solve hs (by exact_mod_cast hz.ne') hx
  have ht := Real.cos_pos_of_mem_Ioo (x:=θ) ⟨by linarith only [hp,hu],hu⟩
  have hs' : 0 < sin α := Real.sin_pos_of_pos_of_lt_pi (hp.trans_le ha)
    (by change startAngle θ ⌊ideal θ⌋₊ < pi; linarith only [hp,hu,hb])
  exact ⟨φ,ϕ,h₁,h₂,h₃,h₄,hd,(equation h₁ h₂ hd ht.ne' hs'.ne' ϕ).mpr he⟩

end Qatlib.Papers.AmpEstBrass00.MainResults.Phases
