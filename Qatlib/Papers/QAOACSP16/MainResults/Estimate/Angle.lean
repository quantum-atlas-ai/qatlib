/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Estimate.Scalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One common mixer angle at bounded arity

Choose the angle before seeing the particular support or the
clause draw. The linear term then dominates the sum of every
higher-order flip pattern, uniformly over arities up to k.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Estimate

/-- A mixer angle depending only on the arity bound k. -/
def angle (k : ℕ) := 1 / (4 * (2:ℝ)^k * 2^k) / 2

/-- The positive multiplier of the second moment in the estimated gain. -/
def gain (k : ℕ) := (1/2:ℝ)^k * Real.sin (2*angle k) / 2

/-- A single flip retains a positive coefficient. All the other
subsets together are charged using at most 2^k extra terms. -/
theorem mixer_bounds (k : ℕ) :
    1/2 ≤ Real.cos (2*angle k) ∧ 0 < Real.sin (2*angle k) ∧
    4 * (2:ℝ)^k * Real.sin (2*angle k) ≤ (1/2:ℝ)^k := by
  have he : 2*angle k = 1 / (4 * (2:ℝ)^k * 2^k) := by unfold angle;ring
  have hp : 0 < 2*angle k := by rw [he];positivity
  have hu : 2*angle k ≤ 1 := by
    rw [he,div_le_one (by positivity)]
    have h : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
    nlinarith
  refine ⟨le_trans ?_ Real.one_sub_sq_div_two_le_cos,
    Real.sin_pos_of_pos_of_lt_pi hp (lt_of_le_of_lt hu (by linarith [Real.two_le_pi])),?_⟩
  · nlinarith
  · refine (mul_le_mul_of_nonneg_left (Real.sin_le hp.le) (by positivity : 0 ≤ 4 * (2:ℝ)^k)).trans_eq ?_
    rw [he,div_pow,one_pow]
    field_simp

/-- The coefficient used for all nonempty supports is strictly positive. -/
theorem gain_pos (k : ℕ) : 0 < gain k :=
  half_pos (mul_pos (by positivity) (mixer_bounds k).2.1)

/-- The depth-independent lower bound on the cosine power of
a clause containing at most k sites. -/
theorem cosine_power {k d : ℕ} (hd : d ≤ k) :
    (1/2:ℝ)^k ≤ Real.cos (2*angle k)^d := by
  have hc := (mixer_bounds k).1
  exact (pow_le_pow_left₀ (by norm_num) hc k).trans
    (pow_le_pow_of_le_one (by linarith) (Real.cos_le_one _) hd)

/-- Charge every possible higher-order subset its worst upper
bound and retain half of a single leading term. -/
theorem budget {k n : ℕ} (hn : n ≤ 2^k) {x : ℝ} (hx : 0 ≤ x) :
    gain k * x ≤ (1/2:ℝ)^k * Real.sin (2*angle k) * x -
      n * (Real.sin (2*angle k)^2 * (2*x)) := by
  have hn' : (n : ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hn
  have hs := (mixer_bounds k).2.1
  have he := mul_le_mul_of_nonneg_right hn' (show 0 ≤ Real.sin (2*angle k)^2 * (2*x) by positivity)
  have hf := mul_le_mul_of_nonneg_right (mixer_bounds k).2.2
    (show 0 ≤ Real.sin (2*angle k) * x by positivity)
  unfold gain
  linarith

end Qatlib.Papers.QAOACSP16.MainResults.Estimate
