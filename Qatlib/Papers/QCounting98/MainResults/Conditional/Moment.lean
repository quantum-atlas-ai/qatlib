/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Conditional.InteriorBins
public import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.StaticLchs.FiniteTrigonometricSums
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The probability of a successful search-register measurement before the Fourier transform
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

/-- The average success probability before the final clock measurement. -/
def meanSin (P : ℕ) (φ : ℝ) :=
  (∑ m : Fin P, sin ((2*(m.val:ℝ)+1)*(pi*φ)) ^ 2) / P

/-- Concavity of sine on a quadrant supplies a lower bound on the
denominator, uniform even on a grid of size four. -/
theorem denominator (hl : 0 ≤ φ) (hu : φ ≤ 1/4) :
    4*φ ≤ sin (2*(pi*φ)) := by
  have hh := Real.mul_le_sin
    (show 0 ≤ 2*(pi*φ) by positivity)
    (show 2*(pi*φ) ≤ pi/2 by nlinarith [Real.pi_pos])
  apply le_trans _ hh
  field_simp
  linarith

/-- The two data branches have generally different weights. -/
theorem moment (hp : 0 < P) (hl : 0 < φ) (hu : φ ≤ 1/4) (he : (P:ℝ)*φ = f) :
    meanSin P φ = 1/2 - sin (4*pi*f)/(4*P*sin (2*(pi*φ))) := by
  have hs : 0 < sin (2*(pi*φ)) := lt_of_lt_of_le (by positivity) (denominator hl.le hu)
  have hi (m : Fin P) : sin ((2*(m.val:ℝ)+1)*(pi*φ))^2 =
      (1-cos ((2*(m.val:ℝ)+1)*(2*(pi*φ)))) / 2 := by
    rw [show (2*(m.val:ℝ)+1)*(2*(pi*φ)) = 2*((2*(m.val:ℝ)+1)*(pi*φ)) by ring,
      Real.cos_two_mul_eq_one_sub]
    ring
  have hb : (∑ m : Fin P, cos ((2*(m.val:ℝ)+1)*(2*(pi*φ)))) =
      sin (4*pi*f)/(2*sin (2*(pi*φ))) := by
    rw [Fin.sum_univ_eq_sum_range (fun m => cos ((2*(m:ℝ)+1)*(2*(pi*φ)))) P,
      cosine_odd_sum _ _ hs.ne', show 2*(P:ℝ)*(2*(pi*φ))=4*pi*f by rw [← he];ring]
  unfold meanSin
  simp_rw [hi]
  rw [← sum_div, sum_sub_distrib, hb, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  field_simp
  ring

end Qatlib.Papers.QCounting98.MainResults.Conditional
