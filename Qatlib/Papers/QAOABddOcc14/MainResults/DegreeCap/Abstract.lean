/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.DegreeCap.Lower
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Recover the exact coefficient under the abstract’s different occurrence convention
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.DegreeCap

variable {n : ℕ}

open Real (sqrt sin cos exp log)
open Joint (angle)

variable {d : ℕ}

open Incidence
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-- The two meanings of D cannot be interchanged at a fixed finite
degree. The profile for at most d+1 total occurrences is strictly above
the proposed target when the latter also uses d+1. -/
theorem abstract_margin (d : ℕ) :
    Latin.target (d+1) < Latin.profile d (angle (d+1)) := by
  have hp : 0 < angle (d+1) := by unfold angle; positivity
  have hb := base_pos d
  have hs := sin_lower d
  have hc := cos_lower d
  have hi : 1 / (2 * sqrt (3 * exp 1) * sqrt ((d+1:ℕ):ℝ)) =
      1/2 * (angle (d+1) * exp (-(1/2))) := by
    rw [angle,Real.sqrt_mul (by norm_num),← Real.exp_half,Real.exp_neg]
    ring
  rw [Latin.target,Latin.profile,hi,mul_assoc (1/2:ℝ) (sin _)]
  refine add_lt_add_right (mul_lt_mul_of_pos_left ?_ (by norm_num)) _
  calc
    _ < angle (d+1) * base d ^ (3*d+1) := mul_lt_mul_of_pos_left (cushion d) hp
    _ = angle (d+1) * base d * base d ^ (3*d) := by ring
    _ ≤ _ := mul_le_mul hs (pow_le_pow_left₀ hb.le hc _) (by positivity)
      ((mul_pos hp hb).le.trans hs)

variable (T : Finset (Triple n))

/-- The sign-averaged mean of the measured count beats the precise
coefficient in the abstract for every positive full degree. -/
theorem abstract_mean (hb : bounded T d) (hm : 0 < T.card) :
    T.card * Latin.target (d+1) <
      (Joint.law T (angle (d+1))).expect (Joint.score T) := by
  have hs := (mul_pos (by unfold angle; positivity : 0 < angle (d+1)) (base_pos d)).le.trans
    (sin_lower d)
  exact (mul_lt_mul_of_pos_left (abstract_margin d) (by positivity)).trans_le
    (Joint.profile_bound T _ hb hs ((base_pos d).le.trans (cos_lower d)))

/-- At a fixed full degree the output itself attains the exact printed
fraction with high probability, with an explicit failure term of order
1/m over both signs and measurements. -/
theorem abstract_probability (hb : bounded T d) (hm : 0 < T.card) :
    1 - (Joint.spread d / (Latin.profile d (angle (d+1)) - Latin.target (d+1))^2) / T.card ≤
      Joint.success T (angle (d+1)) (T.card * Latin.target (d+1)) := by
  have hs := (mul_pos (by unfold angle; positivity : 0 < angle (d+1)) (base_pos d)).le.trans
    (sin_lower d)
  have h := Joint.typical T _ hb hs ((base_pos d).le.trans (cos_lower d)) hm
    (sub_pos.mpr (abstract_margin d))
  rw [sub_sub_cancel] at h
  exact h

end Qatlib.Papers.QAOABddOcc14.MainResults.DegreeCap
