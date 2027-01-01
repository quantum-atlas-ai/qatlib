/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.Decomposition
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Binomial coefficients at the population scale

For a population n minus a fixed number of exposed vertices the
scaled count converges to the reciprocal factorial. The same bound
holds uniformly for every smaller population.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Cavity


open Filter Topology

/-- Removing a fixed number of sites leaves a fraction tending to one. -/
theorem ratio_limit (r : ℕ) :
    Tendsto (fun n : ℕ => ((n-r:ℕ):ℝ) / n) atTop (𝓝 1) := by
  have he : Tendsto (fun n : ℕ => 1 - (r:ℝ)/n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (r:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)) |>.const_sub 1
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop r,eventually_gt_atTop (0:ℕ)] with n hr hn
  rw [Nat.cast_sub hr,sub_div,div_self (show (n:ℝ) ≠ 0 by positivity)]

/-- The corresponding without-replacement correction tends to one. -/
theorem falling_limit (r k : ℕ) :
    Tendsto (fun n : ℕ => ((n-r).descFactorial k : ℝ) / (n:ℝ)^k) atTop (𝓝 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := (ratio_limit (r+k)).mul ih
    rw [one_mul] at h
    refine h.congr (fun n => ?_)
    simp only [Nat.descFactorial_succ,Nat.sub_sub,Nat.cast_mul,div_mul_div_comm,pow_succ']

theorem coefficient_limit (r k : ℕ) :
    Tendsto (fun n : ℕ => ((n-r).choose k : ℂ) / (n:ℂ)^k)
      atTop (𝓝 (1/(k.factorial:ℂ))) := by
  have hx := (Complex.continuous_ofReal.tendsto _).comp
    ((falling_limit r k).div_const (k.factorial:ℝ))
  simp only [Function.comp_def,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_pow,Complex.ofReal_natCast] at hx
  refine hx.congr (fun n => ?_)
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,div_right_comm,
    mul_div_cancel_left₀ _ (by exact_mod_cast k.factorial_pos.ne')]

theorem coefficient_bound {m n : ℕ} (hm : m ≤ n) (hn : 0 < n) (k : ℕ) :
    ‖(m.choose k : ℂ) / (n:ℂ)^k‖ ≤ 1/(k.factorial:ℝ) := by
  rw [norm_div,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
  have hh : (m:ℝ)^k ≤ (n:ℝ)^k := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm) _
  rw [div_le_iff₀ (by positivity),one_div,inv_mul_eq_div]
  exact (Nat.choose_le_pow_div k m).trans (div_le_div_of_nonneg_right hh (by positivity))

end Qatlib.Papers.QAOADepthCut22.MainResults.Cavity
