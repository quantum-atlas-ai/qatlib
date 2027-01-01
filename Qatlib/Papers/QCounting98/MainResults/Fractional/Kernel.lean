/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.CountRel.Corollary
public import Qatlib.Papers.QCounting98.MainResults.Conditional.Cosine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An exact folded-bin identity for testing nonbinary final grids
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Fractional

open Real (pi sin cos)
open Finset hiding pi
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Papers.QCounting98.MainResults.CountRel
open Qatlib.Papers.QCounting98.MainResults.Repetition
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix (chance positive_chance exclude)
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Classical

variable {N P : ℕ} {φ a b : ℝ}

private theorem chord (x : ℝ) :
    ‖Complex.exp (2 * pi * Complex.I * x) - 1‖ = 2 * |sin (pi*x)| := by
  have he : (2 * pi * Complex.I * x : ℂ) = Complex.I * ((2*pi*x : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, show 2*pi*x/2 = pi*x by ring,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- The geometric expression without dividing by a potentially zero sine. -/
theorem kernel (φ : ℝ) (z : Fin P) :
    (P : ℝ)^2 * ‖qpeKernel P φ z‖^2 * sin (pi*φ-pi*z.val/P)^2 =
      sin (P*(pi*φ))^2 := by
  have hp : 0 < P := (Nat.zero_le _).trans_lt z.isLt
  have ht := congrArg norm (qpeKernel_geometric_identity P φ z hp)
  have hd := chord ((P : ℝ)*φ)
  have hs := chord (φ-z.val/(P : ℝ))
  push_cast at hd hs ht
  simp only [norm_mul, Complex.norm_natCast, hd, hs] at ht
  have hb := congrArg (fun x : ℝ => x^2) ht
  simp only [mul_pow, sq_abs] at hb
  rw [show pi*φ-pi*z.val/P = pi*(φ-z.val/P) by ring, mul_left_comm (P:ℝ) pi φ]
  linarith only [hb]

private theorem product (x y : ℝ) :
    sin (x-y) * sin (x+y) = sin x ^ 2 - sin y ^ 2 := by
  rw [Real.sin_sub, Real.sin_add]
  linear_combination sin x^2*(Real.cos_sq' y) - sin y^2*(Real.cos_sq' x)

private theorem total (x y : ℝ) :
    sin (x-y)^2 + sin (x+y)^2 = 2*(sin x^2 + sin y^2 - 2*sin x^2*sin y^2) := by
  rw [Real.sin_sub, Real.sin_add]
  have h := Real.cos_sq' x
  have h' := Real.cos_sq' y
  linear_combination 2*sin y^2*h + 2*sin x^2*h'

/-- For a reflected pair, the sum of the two masses times the squared
gap depends only on squared sine values. The zero and half-turn labels
must be counted once instead of twice. -/
theorem pair (φ : ℝ) (z : Fin P) :
    let a := sin (pi*φ)^2
    let b := sin (pi*z.val/P)^2
    (P:ℝ)^2 * (‖qpeKernel P φ z‖^2 + ‖qpeKernel P φ (mirror z)‖^2) * (a-b)^2 =
      2*sin (P*(pi*φ))^2 * (a+b-2*a*b) := by
  dsimp only
  have hr := kernel (-φ) z
  rw [show pi*(-φ)-pi*z.val/P = -(pi*φ+pi*z.val/P) by ring,
    Real.sin_neg, neg_sq, show P*(pi*(-φ)) = -(P*(pi*φ)) by ring,
    Real.sin_neg, neg_sq] at hr
  rw [kernel_mirror, ← product, mul_pow]
  have hs := total (pi*φ) (pi*z.val/P)
  linear_combination sin (pi*φ+pi*z.val/P)^2 * kernel φ z +
    sin (pi*φ-pi*z.val/P)^2 * hr + sin (P*(pi*φ))^2 * hs

end Qatlib.Papers.QCounting98.MainResults.Fractional
