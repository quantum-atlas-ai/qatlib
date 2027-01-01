/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Fractional.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rational upper bounds for the precision-32 pilot and precision-48 last call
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

private theorem nonneg (φ : ℝ) (P j : ℕ) : 0 ≤ bin P φ j := by
  unfold bin mass
  exact sum_nonneg fun _ _ => sq_nonneg _

private theorem twice (x : ℝ) : sin (2*x)^2 = 4*sin x^2*(1-sin x^2) := by
  rw [Real.sin_two_mul, mul_pow, mul_pow, Real.cos_sq']
  ring

private theorem triple (x : ℝ) :
    sin (3*x)^2 = sin x^2*(3-4*sin x^2)^2 := by
  rw [Real.sin_three_mul]
  ring

/-- Four doublings after a triple angle give an exact rational bound,
without approximating the input angle. -/
theorem numerator (hφ : sin (pi*φ)^2 = 93/4096) :
    sin (48*(pi*φ))^2 ≤ 688/1000 := by
  rw [show 48*(pi*φ) = 2*(2*(2*(2*(3*(pi*φ))))) by ring]
  simp only [twice, triple, hφ]
  norm_num

/-- Even the unamplified pilot continues with probability below 99/200. -/
theorem pilot_mass (hφ : sin (pi*φ)^2 = 93/4096) :
    mass φ (fun z => sourceFold 32 z ≤ 1) ≤ 99/200 := by
  have h₀ := origin (P := 32) (by decide) hφ
  have h₁ := pair_eq (P := 32) φ 1 (by decide) (by decide) hφ rfl
  norm_num only [Nat.cast_ofNat, Nat.cast_one, mul_one] at h₀ h₁
  have hs := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one (32*(pi*φ))) 2
  rw [sq_abs, one_pow] at hs
  have hlow := sq_nonneg (sin (pi/32))
  have hhigh : sin (pi/32)^2 ≤ 1/100 := by
    have he := Real.sin_sq_le_sq (x := pi/32)
    linarith [Qatlib.Papers.QCounting98.MainResults.Conditional.pi_sq]
  have hgap : (93/4096 - 1/100 : ℝ)^2 ≤ (93/4096 - sin (pi/32)^2)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hn := mul_le_mul_of_nonneg_left hgap (nonneg φ 32 1)
  have he := mul_le_mul_of_nonneg_right hs (show
    0 ≤ 93/4096 + sin (pi/32)^2 - 2*(93/4096)*sin (pi/32)^2 by linarith)
  rw [continuing]
  linarith only [h₀,h₁,hs,hn,he,hhigh,nonneg φ 32 1]

/-- The entire desired-event probability will be bounded by this one bin. -/
theorem final_mass (hφ : sin (pi*φ)^2 = 93/4096) (hb : sin (pi/24)^2 ≤ 1705/100000) :
    bin 48 φ 2 ≤ 73/100 := by
  have h₁ := pair_eq (P := 48) φ 2 (by decide) (by decide) hφ rfl
  norm_num at h₁
  rw [show pi*2/48 = pi/24 by ring] at h₁
  have hgap : (93/4096 - 1705/100000 : ℝ)^2 ≤ (93/4096 - sin (pi/24)^2)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hn := mul_le_mul_of_nonneg_left hgap (nonneg φ 48 2)
  have he := mul_le_mul_of_nonneg_right (numerator hφ) (show
    0 ≤ 93/4096 + sin (pi/24)^2 - 2*(93/4096)*sin (pi/24)^2 by
      linarith [sq_nonneg (sin (pi/24))])
  linarith only [h₁,hb,hn,he]

end Qatlib.Papers.QCounting98.MainResults.Fractional
