/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Ordinary.Family

@[expose] public section

/-!
# Separating physical time from normalized evolution cost
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.PhysicalTime

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Ordinary
open Qatlib.Papers.LindbladSim16.MainResults.Native (factor)

variable {D n m q : ℕ} {s t ε c : ℝ}

/-- The regularized time grows at most linearly with a bound on
the Pauli coefficient scale. -/
theorem time (ht : 0 ≤ t) (hc : 0 ≤ c) (hs : s ≤ c) :
    scale (t*s) ≤ (c+1)*scale t := by
  have hv : t ≤ scale t := le_max_right _ _
  refine max_le ?_ ?_
  · exact (time_ge t).trans (le_mul_of_one_le_left (time_pos t).le (by linarith))
  · rw [mul_comm t]
    exact mul_le_mul (hs.trans (le_add_of_nonneg_right zero_le_one)) hv ht (by positivity)

/-- The logarithm absorbs the size of the coefficient bound. -/
theorem logarithm (ht : 0 ≤ t) (he : 0 < ε) (hc : 0 ≤ c) (hs : s ≤ c) :
    length (t*s) ε ≤ (c+1)*length t ε := by
  have hu := div_le_div_of_nonneg_right (time ht hc hs) (precision_pos he).le
  have hv := Real.log_le_log (div_pos (time_pos _) (precision_pos he)) hu
  rw [mul_div_assoc,Real.log_mul (by positivity) (div_pos (time_pos _) (precision_pos he)).ne'] at hv
  have ha := Real.log_le_sub_one_of_pos (show 0 < c+1 by positivity)
  have hb := mul_le_mul_of_nonneg_left (length_gt t he).le hc
  unfold length at *
  linarith only [hv,ha,hb]

/-- A time factor of max(1,t) gives an all-parameter upper bound
with the coefficient scale entering only as a cubic multiplier. -/
theorem estimate (ht : 0 ≤ t) (he : 0 < ε) (hc : 0 ≤ c) (hs : s ≤ c) :
    factor (scale (t*s)) (accuracy ε) ≤
      4*(c+1)^3*(scale t*length t ε^2) := by
  have h := logarithm ht he hc hs
  have hp := zero_lt_one.trans (length_gt (t*s) he)
  have hh := mul_le_mul (time ht hc hs) (pow_le_pow_left₀ hp.le h 2)
    (sq_nonneg _) (mul_nonneg (by positivity) (time_pos t).le)
  change scale (t*s)*length (t*s) ε^2 / Real.log (length (t*s) ε) ≤ _
  refine (div_le_div₀ (by have ha := time_pos (t*s); have hb := time_pos t; positivity) hh
    (by norm_num : (0:ℝ) < 1/4) (denominator (t*s) he)).trans_eq ?_
  ring

theorem regular_length (ht : 1 ≤ t) (he : 0 < ε) (hu : ε ≤ 2)
    (hx : 1 < Real.log (t/ε)) : length t ε ≤ 4*Real.log (t/ε) := by
  have hp := zero_lt_one.trans_le ht
  rw [length,scale,max_eq_right ht,accuracy,min_eq_left hu,
    show t/(ε/8) = t/ε*2^3 by ring,Real.log_mul (div_pos hp he).ne' (by positivity),
    Real.log_pow,Nat.cast_ofNat]
  linarith only [hx,Real.log_two_lt_d9]

end Qatlib.Papers.LindbladSim16.MainResults.PhysicalTime
