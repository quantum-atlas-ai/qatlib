/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Conditional.Post
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Exact clock readout of a single normalized Fourier character
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Conditional

open Real (pi sqrt sin cos)
open Finset hiding pi
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open scoped Classical

variable {P : ℕ} {φ f : ℝ}
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

variable {N : ℕ}

private theorem character_norm (hP : 0 < P) (φ : ℝ) : Normalized (offGridPhase P φ) := by
  unfold Normalized
  simp only [offGridPhase_apply, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
    Complex.im_ofNat, mul_zero, zero_mul, add_zero, sub_zero, Real.exp_zero,
    mul_one, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

/-- When the two peaks coincide, observing a data label leaves a single
character. The positive Fourier convention reads its reflected label. -/
theorem character (hP : 0 < P) (U : Preparation N) (F : Fin N → Bool) (x : Fin N)
    (k : Fin P) (hk : φ = (k.val : ℝ) / P)
    (hw : wave P U F x = (sqrt N : ℂ)⁻¹ • offGridPhase P φ) :
    weight P U F x = (N:ℝ)⁻¹ ∧ post P U F x = Ket (mirror k) := by
  have hn := U.pos
  have hb : weight P U F x = (N:ℝ)⁻¹ := by
    have hh := character_norm hP φ
    rw [Normalized] at hh
    rw [weight, hw]
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_sum, hh,
      mul_one, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  refine ⟨hb, ?_⟩
  have hz : (sqrt N : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr
    (Nat.cast_pos.mpr hn : 0 < (N:ℝ))).ne'
  rw [post, hb, hw, Real.sqrt_inv, Complex.ofReal_inv, inv_inv, smul_smul,
    mul_inv_cancel₀ hz, one_smul]
  funext z
  have he : ApplyGate (QFTMatrix P) (offGridPhase P φ) z = qpeKernel P φ (mirror z) := by
    simp only [ApplyGate, Matrix.mulVec, dotProduct, qpeKernel, positive_entry z]
  rw [he, hk, (offgrid_phase_geometric_and_periodic P φ (mirror z) hP).2.2 k]
  have hm : mirror z = k ↔ z = mirror k := by
    constructor
    · intro hh
      rw [← hh, mirror_involution P]
    intro hh
    rw [hh, mirror_involution P]
  simp only [Qatlib.Foundations.PureStateMath.Ket, hm]

end Qatlib.Papers.QCounting98.MainResults.Conditional
