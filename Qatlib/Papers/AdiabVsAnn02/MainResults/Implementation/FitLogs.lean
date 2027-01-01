/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitLogValue
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitCoverage
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Certified logarithms of the bit counts and the full path minima

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Finset Real
variable {n m i j k q : ℕ} {a b c d s t x y z u v r p h l g ε δ : ℝ}

namespace TripleFit

variable {N H M J B L U : ℕ} {ξ η : ℝ}

/-- Change the represented expression by an exact equality. -/
theorem Box.Has.congr {I : Box} (hx : I.Has x) (he : x = y) : I.Has y := he ▸ hx

/-- The scale times the natural logarithm of two, with directed rounding. -/
def logTwo : Box := ⟨693147180559945,693147180559946⟩

/-- The same integer checker certifies the common change of scale. -/
theorem log_two : logTwo.Has ((precision:ℝ)*log 2) := by
  refine range_valid (x := (2:ℝ)) (by decide +kernel :
    rangeCheck 2 1 2 693147180559945 693147180559946 = true)
      ?_
  norm_num

/-- Coordinates needed to enclose two logs, with independent powers
of two for the abscissa and ordinate. -/
structure Row where
  /-- Bit count. -/
  n : ℕ
  /-- Divide n by this power of two. -/
  down : ℕ
  /-- Lower scaled log after reduction. -/
  x₁ : ℕ
  /-- Upper scaled log after reduction. -/
  x₂ : ℕ
  /-- Multiply the physical gap by this power of two. -/
  up : ℕ
  /-- Lower reduced log of the gap. -/
  y₁ : ℕ
  /-- Upper reduced log of the gap. -/
  y₂ : ℕ

/-- Rational log certificate checks at both size and spectral coordinates. -/
def Row.check (w : Row) (B L U : ℕ) :=
  rangeCheck w.n (2^w.down) w.n w.x₁ w.x₂ &&
  rangeCheck (L*2^w.up) (2*B) (U*2^w.up) w.y₁ w.y₂

/-- Scaled log of the physical bit count. -/
def Row.logX (w : Row) :=
  (Box.mk w.x₁ w.x₂).plus ((Box.exactInt w.down).times logTwo)

/-- Scaled log of the actual physical gap. -/
def Row.logY (w : Row) :=
  (Box.mk w.y₁ w.y₂).minus ((Box.exactInt w.up).times logTwo)

/-- The two intervals cover the logarithms of the original quantities. -/
def Row.Sound (q : ℕ) (w : Row) :=
  w.logX.Has ((precision:ℝ)*log w.n) ∧ w.logY.Has ((precision:ℝ)*log (symGap q w.n))

private theorem size_log {w : Row} (hn : 0 < w.n)
    (h : rangeCheck w.n (2^w.down) w.n w.x₁ w.x₂ = true) :
    w.logX.Has ((precision:ℝ)*log w.n) := by
  have hh := range_valid h (Set.left_mem_Icc.mpr le_rfl)
  have ht := hh.plus ((Box.integer w.down).times log_two)
  apply ht.congr
  push_cast
  rw [log_div (by positivity) (by positivity),log_pow]
  ring

private theorem gap_log {w : Row} (hB : 0 < B) (hL : 0 < L)
    (hs : Certified q w.n B L U)
    (h : rangeCheck (L*2^w.up) (2*B) (U*2^w.up) w.y₁ w.y₂ = true) :
    w.logY.Has ((precision:ℝ)*log (symGap q w.n)) := by
  unfold Certified level at hs
  push_cast at hs
  have hp := (show 0 < (L:ℝ)/(2*B) by positivity).trans hs.1
  have ht := range_valid h (x := symGap q w.n*2^w.up) (by
    push_cast
    rw [← div_mul_eq_mul_div,← div_mul_eq_mul_div]
    exact ⟨mul_le_mul_of_nonneg_right hs.1.le (by positivity),
      mul_le_mul_of_nonneg_right hs.2.le (by positivity)⟩)
  have he := ht.minus ((Box.integer w.up).times log_two)
  apply he.congr
  push_cast
  rw [log_mul hp.ne' (by positivity),log_pow]
  ring

/-- Both logs follow from the spectral certificate and exact arithmetic. -/
theorem Row.sound {w : Row} (hn : 0 < w.n) (hB : 0 < B) (hL : 0 < L)
    (hs : Certified q w.n B L U) (h : w.check B L U = true) : w.Sound q :=
  ⟨size_log hn ((Bool.and_eq_true _ _ |>.mp h).1),
    gap_log hB hL hs ((Bool.and_eq_true _ _ |>.mp h).2)⟩

end TripleFit

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
