/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Frequency.Actual

@[expose] public section

/-!
# An exact zero-label probability on the printed preliminary grid of Corollary 4
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.RoughFailure

open Real (pi sqrt)
open Finset
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open scoped Classical

/-- A single marked address in a four-wire database. -/
def singletonInput (i : Fin 16) : Bool := decide (i = 0)

/-- This counterexample has positive weight and obeys the half-domain promise. -/
theorem singleton_weight : (sourceMarked singletonInput).card = 1 := by
  have h : sourceMarked singletonInput = {0} := by
    ext i
    simp [sourceMarked, singletonInput]
  rw [h, card_singleton]

/-- The exact four-bin law of the first `Count(F,√N)` for this oracle. -/
def roughLaw : FinDist (Fin 4) := sample (walsh 2) (walsh 4) singletonInput

private theorem chord (a : ℝ) :
    ‖Complex.exp (2 * pi * Complex.I * a) - 1‖ = 2 * |Real.sin (pi * a)| := by
  have he : (2 * pi * Complex.I * a : ℂ) = Complex.I * ((2*pi*a : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, show 2*pi*a/2 = pi*a by ring,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- The squared Fourier kernel at zero equals `735/1024` when the marked
probability is one sixteenth. The geometric identity has no numerical tolerance. -/
theorem kernel_zero {φ : ℝ} (hφ : Real.sin (pi * φ) ^ 2 = 1 / 16) :
    ‖qpeKernel 4 φ 0‖ ^ 2 = 735 / 1024 := by
  have h4 : Real.sin (pi * (4 * φ)) ^ 2 = 735 / 1024 := by
    rw [show pi * (4 * φ) = 2 * (2 * (pi * φ)) by ring, Real.sin_two_mul,
      Real.sin_two_mul, Real.cos_two_mul_eq_one_sub]
    simp only [mul_pow, Real.cos_sq', hφ]
    norm_num
  have h := congrArg norm (qpeKernel_geometric_identity 4 φ 0 (by decide))
  have h₁ := chord φ
  have h₂ := chord (4 * φ)
  push_cast at h₂
  norm_num [norm_mul, h₁, h₂] at h
  have hs := congrArg (fun x : ℝ => x ^ 2) h
  simp only [mul_pow, sq_abs, hφ, h4] at hs
  linarith

/-- The printed first grid is admissible, yet produces the zero estimate with
probability strictly greater than two thirds. -/
theorem zero_probability : roughLaw.prob 0 = 735 / 1024 := by
  have hp : 0 < (sourceMarked singletonInput).card := by rw [singleton_weight]; decide
  have ht : 2 * (sourceMarked singletonInput).card ≤ 16 := by rw [singleton_weight]; decide
  have ha : Real.sin (pi * phase 16 (sourceMarked singletonInput).card) ^ 2 = 1/16 := by
    rw [phase_probability (by decide) ht, singleton_weight]
    norm_num
  have hh := mixture (P := 4) (N := 16) (walsh 2) (walsh 4) singletonInput
    (by decide) ht hp 0
  dsimp only at hh
  rw [show mirror (0 : Fin 4) = 0 by decide, kernel_zero ha] at hh
  exact hh.trans (by norm_num)

end Qatlib.Papers.QCounting98.MainResults.RoughFailure
