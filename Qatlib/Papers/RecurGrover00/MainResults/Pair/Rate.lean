/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Schedule.Known
public import Qatlib.Papers.GroverArbAmp98.MainResults.IntegerSpacing

@[expose] public section

/-!
# Integer half-period sampling for all nonconstant source frequencies
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Pair

open Word Modes Profile
open Real (pi sqrt sin cos)
open Qatlib.Papers.GroverArbAmp98.MainResults.IntegerSpacing
open Qatlib.Papers.GroverArbAmp98.MainResults.TwoMeasurements

variable {d : ℝ}

/-- A sampled cosine admits either orientation. Use the increasing phase of
length at most π per step, including the high-frequency branch. -/
def rate (d : ℝ) : ℝ := if d ≤ pi/2 then 2*d else 2*(pi-d)

/-- Choose the sign of the unknown phase for analysis only. -/
def start (d φ : ℝ) (t : ℕ) : ℝ :=
  if d ≤ pi/2 then 2*(d*t+φ) else -(2*(d*t+φ))

/-- The frequency used in the two-point integer choice is always admissible. -/
theorem rate_range (hd : 0 < d) (hu : d < pi) : 0 < rate d ∧ rate d ≤ pi := by
  unfold rate
  split <;> constructor <;> linarith

/-- Reflecting the high-frequency branch preserves all integer samples. -/
theorem orient (d φ : ℝ) (t k : ℕ) :
    cos (start d φ t + rate d * k) = cos (2*(d*(↑(t+k):ℝ)+φ)) := by
  unfold start rate
  split
  · push_cast
    congr 1
    ring
  · rw [show -(2*(d*t+φ)) + 2*(pi-d)*k =
      (k:ℝ)*(2*pi)-2*(d*(↑(t+k):ℝ)+φ) by push_cast;ring,Real.cos_nat_mul_two_pi_sub]

/-- The second measured circuit is chosen between two adjacent integer gaps. -/
def second (d : ℝ) (p : ℕ → ℝ) (t : ℕ) : ℝ :=
  mix (rate d) (fun k => p (t+k))

/-- If the printed half-period is integral, no randomization is needed.
This holds on the full frequency interval including d=π/2. -/
theorem exact_spacing (hd : 0 < d) (hu : d < pi) (p : ℕ → ℝ) (t n : ℕ)
    (hn : d*n = pi / 2) : second d p t = p (t+n) := by
  have hp : 0 < (n:ℝ) := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hd.le h,Real.pi_pos]
  have h₁ : (1:ℝ) ≤ n := by
    have : 0 < n := by exact_mod_cast hp
    exact_mod_cast (show 1 ≤ n from this)
  have h₂ : d ≤ pi/2 := by nlinarith
  have he : pi / rate d = n := by
    rw [div_eq_iff (rate_range hd hu).1.ne',rate,ite_eq_left h₂]
    linarith
  exact (exact_gap (rate_range hd hu).1 n he (fun k => p (t+k))).2.2

end Qatlib.Papers.RecurGrover00.MainResults.Pair
