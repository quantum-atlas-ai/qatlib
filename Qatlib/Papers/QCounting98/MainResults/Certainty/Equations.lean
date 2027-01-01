/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Phases.LastIteration

@[expose] public section

/-!
# The two simultaneous complex phase equations on p. 5
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Certainty

open Real (pi sin cos)
open Qatlib.Papers.AmpEstBrass00.MainResults.Phases

variable {θ α φ ϕ : ℝ}

/-- A squared chord gives the real-part relation for a unit phase. -/
theorem chord_sq (u : ℂ) (hu : ‖u‖ = 1) : ‖1 - u‖ ^ 2 = 2 * (1 - u.re) := by
  have hh : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  linarith

/-- Squared modulus of the bad-space diagonal element of a phase-matched iterate. -/
theorem diagonal_sq (u : ℂ) (hu : ‖u‖ = 1) (a : ℝ) :
    ‖(1 - u) * (a : ℂ) + u‖ ^ 2 = 1 - ‖1 - u‖ ^ 2 * a * (1 - a) := by
  have hh : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu, one_pow]
  rw [chord_sq u hu, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.sub_im,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im]
  linear_combination (1 - a) ^ 2 * hh

/-- Matching the actual last-iterate bad amplitude forces the other displayed
equation, including the factor `2a`. -/
theorem real_part (hc : cos θ ≠ 0) (h : cancel θ α φ ϕ) :
    (cos α / cos θ) ^ 2 = 2 * sin θ ^ 2 * (1 - (phase φ).re) := by
  let a := sin θ ^ 2
  let l := cos α / cos θ
  let d := ‖1 - phase φ‖ ^ 2
  have hh := congrArg (fun z : ℂ => ‖z‖ ^ 2) h
  have he : d * a * sin α ^ 2 = (1 - d*a*(1-a)) * l^2 := by
    unfold d a l
    rw [← diagonal_sq _ (phase_norm _)]
    simpa only [norm_mul, mul_pow, phase_norm, one_pow, one_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Complex.ofReal_pow, norm_div, div_pow] using hh
  have hn : sin α ^ 2 + (1 - a) * l ^ 2 = 1 := by
    have hs : 1 - a = cos θ ^ 2 := (Real.cos_sq' _).symm
    rw [hs, show l = cos α / cos θ from rfl, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hc)]
    exact Real.sin_sq_add_cos_sq _
  have hl : l ^ 2 = d * a := by linarith only [he, congrArg (fun x => d * a * x) hn]
  rw [show (cos α / cos θ) ^ 2 = d * a from hl]
  unfold d a
  rw [chord_sq _ (phase_norm _)]
  ring

/-- In the original normalization `k = sin α / sin θ` and `l = cos α / cos θ`,
both printed constraints hold for the same two unit complex phases. -/
theorem both (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (h : cancel θ α φ ϕ) :
    let a := sin θ ^ 2
    let k := sin α / sin θ
    let l := cos α / cos θ
    ‖phase φ‖ = 1 ∧ ‖phase ϕ‖ = 1 ∧ l ^ 2 = 2*a*(1-(phase φ).re) ∧
      phase ϕ * (1 - phase φ) * (a : ℂ) * k -
        ((1 - phase φ) * (a : ℂ) + phase φ) * l = 0 := by
  intro a k l
  refine ⟨phase_norm _, phase_norm _, real_part hc h, sub_eq_zero.mpr ?_⟩
  unfold a k l
  rw [Complex.ofReal_pow, mul_comm _ ((sin α / sin θ : ℝ) : ℂ), coefficient hs h, mul_comm]

end Qatlib.Papers.QCounting98.MainResults.Certainty
