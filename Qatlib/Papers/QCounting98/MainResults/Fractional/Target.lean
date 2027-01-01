/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Fractional.Mass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Only folded label two can give the required relative accuracy at the chosen input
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

theorem target_upper : sin (pi/24)^2 ≤ 1705/100000 := by
  have hs : 1732/1000 ≤ Real.sqrt 3 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hh := Real.cos_two_mul (pi/12)
  rw [show 2*(pi/12) = pi/6 by ring, Real.cos_pi_div_six] at hh
  have hp : 0 ≤ cos (pi/12) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have he : 9659/10000 ≤ cos (pi/12) := by nlinarith
  have ht := Real.cos_two_mul_eq_one_sub (pi/24)
  rw [show 2*(pi/24)=pi/12 by ring] at ht
  linarith

theorem upper_miss : 38/1000 ≤ sin (pi/16)^2 := by
  have hs : Real.sqrt 2 ≤ 14143/10000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hh := Real.cos_two_mul (pi/8)
  rw [show 2*(pi/8) = pi/4 by ring, Real.cos_pi_div_four] at hh
  have he : cos (pi/8) ≤ 924/1000 := by nlinarith
  have ht := Real.cos_two_mul_eq_one_sub (pi/16)
  rw [show 2*(pi/16)=pi/8 by ring] at ht
  linarith

/-- The exact relative target for `t=93` and `c=3/2`. -/
def succeeds (x : ℝ) : Prop := |x - 93| < 93/(3/2)

theorem only_two (z : Fin 48) (h : succeeds (result 4096 z)) :
    sourceFold 48 z = 2 := by
  let y := sourceFold 48 z
  have hmax : y ≤ 24 := by unfold y sourceFold; omega
  have hy : (y:ℝ) ≤ 24 := by exact_mod_cast hmax
  have he : result 4096 z = 4096*sin (pi*y/48)^2 := by
    unfold result foldedEstimate y
    norm_num
  rw [succeeds, he, abs_lt] at h
  have hp : 0 ≤ pi*y/48 := by positivity
  have hh : pi*y/48 ≤ pi/2 := by nlinarith [Real.pi_pos]
  rcases lt_trichotomy y 2 with hl | heq | hu
  · have hx : (y : ℝ) ≤ 1 := by exact_mod_cast (show y ≤ 1 by omega)
    have hs := pow_le_pow_left₀ hp (show pi*y/48 ≤ pi/48 by nlinarith [Real.pi_pos]) 2
    have hr := Real.sin_sq_le_sq (x := pi*y/48)
    linarith [Qatlib.Papers.QCounting98.MainResults.Conditional.pi_sq]
  · exact heq
  have hx : 3 ≤ (y:ℝ) := by exact_mod_cast (show 3 ≤ y by omega)
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(pi / 2) ≤ pi/16 by linarith [Real.pi_pos]) hh (by nlinarith [Real.pi_pos])
  have ht := Real.sin_nonneg_of_mem_Icc
    (show pi/16 ∈ Set.Icc 0 pi from ⟨by positivity, by linarith [Real.pi_pos]⟩)
  linarith [pow_le_pow_left₀ ht hs 2, upper_miss]

end Qatlib.Papers.QCounting98.MainResults.Fractional
