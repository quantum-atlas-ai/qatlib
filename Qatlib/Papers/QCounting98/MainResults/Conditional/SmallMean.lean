/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Conditional.Moment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A quadratic lower bound on the rare success branch near frequency zero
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

private theorem odd_squares (P : ℕ) :
    (∑ m : Fin P, (2*(m.val : ℝ)+1)^2) = P*(4*(P:ℝ)^2-1)/3 := by
  rw [Fin.sum_univ_eq_sum_range (fun m => (2*(m:ℝ)+1)^2) P]
  induction P with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private theorem lower_term (hl : 0 < φ) (hu : (P : ℝ) * φ ≤ 1/4) (m : Fin P) :
    4*φ^2*(2*(m.val:ℝ)+1)^2 ≤ sin ((2*(m.val:ℝ)+1)*(pi*φ))^2 := by
  have hx : 2*(m.val:ℝ)+1 ≤ 2*(P:ℝ) := by
    exact_mod_cast (show 2*m.val+1 ≤ 2*P by omega)
  have hy : (2*(m.val:ℝ)+1)*(pi*φ) ≤ pi/2 := by
    linarith only [mul_le_mul_of_nonneg_right hx (show 0 ≤ pi*φ by positivity),
      mul_le_mul_of_nonneg_left hu Real.pi_pos.le]
  have he := Real.mul_le_sin (by positivity) hy
  have hq := pow_le_pow_left₀ (by positivity) he 2
  exact le_trans (le_of_eq (by field_simp; ring)) hq

/-- The good and bad probabilities both dominate `5 f²`, even though the
good probability tends to zero at the endpoint. -/
theorem small_mean (hp : 4 ≤ P) (hl : 0 < φ) (hu : φ ≤ 1/4)
    (he : (P:ℝ)*φ = f) (hf : f ≤ 1/4) :
    5*f^2 ≤ meanSin P φ ∧ 5*f^2 ≤ 1-meanSin P φ := by
  have hn : 4 ≤ (P:ℝ) := by exact_mod_cast hp
  have hpos : 0 < (P:ℝ) := by linarith
  have hfp : 0 < f := by rw [← he]; positivity
  constructor
  · have h := sum_le_sum (s := univ)
      (fun i _ => lower_term hl (he.le.trans hf) i)
    rw [← mul_sum, odd_squares] at h
    rw [meanSin, le_div_iff₀ hpos, ← he]
    apply le_trans _ h
    have hh : 4 ≤ (P:ℝ)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (P:ℝ)*φ^2 by positivity)]
  rw [moment (by omega) hl hu he]
  have hs := Real.sin_nonneg_of_mem_Icc
    (show 4*pi*f ∈ Set.Icc 0 pi from ⟨by positivity, by nlinarith [Real.pi_pos]⟩)
  have hd := denominator hl.le hu
  have hc := div_nonneg hs
    (show 0 ≤ 4*(P : ℝ)*sin (2*(pi*φ)) from mul_nonneg (by positivity) (by linarith))
  nlinarith

end Qatlib.Papers.QCounting98.MainResults.Conditional
