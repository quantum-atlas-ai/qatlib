/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Order

@[expose] public section

/-!
# A physical time and accuracy window with diverging ratio
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Unscaled

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.GateBound


variable {n g : ℕ} {A : Type} [Fintype A] [DecidableEq A]

variable {t : ℝ}

/-- At t between one and the system width, the tolerance is at
most 1/8 and the logarithmic ratio grows linearly in n. -/
def tolerance (n : ℕ) (t : ℝ) := t * accuracy (n+1)

theorem tolerance_pos (n : ℕ) (ht : 0 < t) : 0 < tolerance n t :=
  mul_pos ht (accuracy_pos _)

theorem tolerance_le (ht : t ≤ n+2) : tolerance n t ≤ 1/8 := by
  have hn : (n:ℝ)+2 ≤ 2^(n+1) := by
    exact_mod_cast (show n+2 ≤ 2^(n+1) from Nat.lt_two_pow_self)
  rw [tolerance,accuracy,←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [ht,hn,show (0:ℝ) < 2^(n+1) by positivity]

theorem ratio (n : ℕ) (ht : 0 < t) : t / tolerance n t = (2:ℝ)^(7+(n+1)) := by
  rw [tolerance,show t/(t*accuracy (n+1)) = 1/accuracy (n+1) by
    have := accuracy_pos (n+1)
    field_simp,accuracy,pow_add (2:ℝ) 7 (n+1)]
  norm_num

theorem logarithm (n : ℕ) (ht : 0 < t) :
    Real.log (t / tolerance n t) = (n+8:ℝ)*Real.log 2 := by
  rw [ratio n ht,Real.log_pow]
  push_cast
  ring

theorem interval (hn : 1 ≤ n) (ht : 0 < t) :
    1 < Real.log (t/tolerance n t) ∧ Real.log (t/tolerance n t) ≤ 9*n := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [logarithm n ht]
  have ha := mul_lt_mul_of_pos_left Real.log_two_gt_d9
    (show (0:ℝ) < n+8 by positivity)
  have hb := mul_lt_mul_of_pos_left Real.log_two_lt_d9
    (show (0:ℝ) < n+8 by positivity)
  constructor <;> linarith only [hp,ha,hb]

end Qatlib.Papers.LindbladSim16.MainResults.Unscaled
