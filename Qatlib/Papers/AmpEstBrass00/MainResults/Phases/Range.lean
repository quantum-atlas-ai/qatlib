/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Phases.Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact attainable range of the last-step quotient
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Phases

open scoped Classical
open Real (sqrt pi)

open Real (sin cos)

variable {θ α φ ϕ : ℝ} {m : ℕ}

/-- Right-hand side of Equation (12). Only nonsingular phases are used. -/
def rhs (θ φ ϕ : ℝ) := phase ϕ * (sin (2*θ):ℂ) / denominator θ φ

theorem available (θ : ℝ) {r : ℝ} (hr : |cos (2*θ)| ≤ r) :
    ∃ φ : ℝ, 0 < φ ∧ φ < 2*pi ∧ ‖denominator θ φ‖ = r := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at h
  obtain ⟨φ,hp,hu,he⟩ := coord_choice (sqrt (r^2 - cos (2*θ)^2))
  refine ⟨φ,hp,hu,?_⟩
  apply (sq_eq_sq₀ (norm_nonneg _) ((abs_nonneg _).trans hr)).mp
  rw [denominator_sq,he,Real.sq_sqrt (sub_nonneg.mpr h)]
  ring

theorem solve (hs : 0 < sin (2*θ)) {z : ℂ} (hz : z ≠ 0)
    (hb : ‖z‖ * |cos (2*θ)| ≤ sin (2*θ)) :
    ∃ φ ϕ : ℝ, 0 < φ ∧ φ < 2*pi ∧ 0 ≤ ϕ ∧ ϕ < 2*pi ∧
      denominator θ φ ≠ 0 ∧ rhs θ φ ϕ = z := by
  have hz' := norm_pos_iff.mpr hz
  have he : |cos (2*θ)| ≤ sin (2*θ) / ‖z‖ :=
    (le_div_iff₀ hz').mpr (by rw [mul_comm]; exact hb)
  obtain ⟨φ,hp,hu,hd⟩ := available θ he
  have hn : denominator θ φ ≠ 0 := norm_pos_iff.mp (hd.symm ▸ div_pos hs hz')
  have hq : ‖z * denominator θ φ / (sin (2*θ):ℂ)‖ = 1 := by
    rw [norm_div,norm_mul,hd,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
    field_simp
  obtain ⟨ϕ,hl,hh,hϕ⟩ := phase_choice _ hq
  refine ⟨φ,ϕ,hp,hu,hl,hh,hn,?_⟩
  rw [rhs,hϕ,div_mul_cancel₀ _ (by exact_mod_cast hs.ne'),mul_div_cancel_right₀ _ hn]

theorem necessary (hs : 0 < sin (2*θ)) (hd : denominator θ φ ≠ 0)
    (ϕ : ℝ) : ‖rhs θ φ ϕ‖ * |cos (2*θ)| ≤ sin (2*θ) := by
  have h : |cos (2*θ)| ≤ ‖denominator θ φ‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sq_abs,denominator_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [rhs,norm_div,norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,
    div_mul_eq_mul_div,div_le_iff₀ (norm_pos_iff.mpr hd)]
  exact mul_le_mul_of_nonneg_left h hs.le

theorem range_iff (hs : 0 < sin (2*θ)) {z : ℂ} (hz : z ≠ 0) :
    (∃ φ ϕ : ℝ, 0 < φ ∧ φ < 2*pi ∧ 0 ≤ ϕ ∧ ϕ < 2*pi ∧
      denominator θ φ ≠ 0 ∧ rhs θ φ ϕ = z) ↔
      ‖z‖ * |cos (2*θ)| ≤ sin (2*θ) := by
  refine ⟨?_,solve hs hz⟩
  rintro ⟨φ,ϕ,_,_,_,_,hd,rfl⟩
  exact necessary hs hd ϕ

end Qatlib.Papers.AmpEstBrass00.MainResults.Phases
