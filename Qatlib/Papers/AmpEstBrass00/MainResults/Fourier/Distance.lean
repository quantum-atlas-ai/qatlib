/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.OffGridQPE
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From nearest integer to shortest angular displacement
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Fourier

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath
open scoped Matrix

variable {M : ℕ}


/-- The nearest-integer convention in the implementation attains the
minimum in Definition 9, including ties at half-integer differences. -/
theorem attained (x y : ℝ) :
    IsLeast {d : ℝ | ∃ n : ℤ, d = |(n:ℝ)+y-x|} (phaseDistance x y) := by
  have he (n : ℤ) : |(n:ℝ)+y-x| = |x-y-(n:ℝ)| := by
    rw [show (n:ℝ)+y-x = -(x-y-(n:ℝ)) by ring,abs_neg]
  refine ⟨⟨⌊x-y+1/2⌋,?_⟩,?_⟩
  · rw [he]
    rfl
  · rintro d ⟨n,rfl⟩
    rw [he]
    exact phaseDistance_le_integer_distance x y n

/-- Point on the unit circle, from a phase measured in turns. -/
def point (x : ℝ) := Complex.exp ((↑(2*pi*x) : ℂ) * Complex.I)

/-- Circular arc from phase x, traversing a directed angle t in radians. -/
def turn (x t u : ℝ) := Complex.exp ((↑(2*pi*x+u*t) : ℂ) * Complex.I)

theorem turn_endpoint (x y t : ℝ) :
    turn x t 1 = point y ↔ ∃ n : ℤ, t = 2*pi*((n:ℝ)+y-x) := by
  rw [turn,point,one_mul,Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n,?_⟩
    have h := congrArg Complex.im hn
    simp [Complex.mul_im,Complex.mul_re] at h
    linarith only [h]
  · rintro ⟨n,rfl⟩
    refine ⟨n,?_⟩
    push_cast
    ring

theorem angular_distance (x y : ℝ) :
    IsLeast {d : ℝ | ∃ t, turn x t 1 = point y ∧ d = |t|}
      (2*pi*phaseDistance x y) := by
  obtain ⟨⟨n,hn⟩,hmin⟩ := attained x y
  have ha : 0 ≤ 2*pi := by positivity
  constructor
  · refine ⟨2*pi*((n:ℝ)+y-x),(turn_endpoint x y _).mpr ⟨n,rfl⟩,?_⟩
    rw [hn,abs_mul,abs_of_nonneg ha]
  · rintro d ⟨t,he,rfl⟩
    obtain ⟨z,rfl⟩ := (turn_endpoint x y t).mp he
    rw [abs_mul,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (hmin ⟨z,rfl⟩) ha

end Qatlib.Papers.AmpEstBrass00.MainResults.Fourier
