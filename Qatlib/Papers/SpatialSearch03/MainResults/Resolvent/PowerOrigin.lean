/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PowerLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A lower bound from the zero mode of the regularized quadrature

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

/-- The Fejér taper retains the origin. -/
theorem taper_at_zero (j : ℕ) : taper j 0 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [taper,ih]

/-- At the origin the final increment already controls the quotient below. -/
theorem quotient_zero_lower (j : ℕ) :
    ((2:ℝ)^j)^2 ≤ quotient (j+1) 0 := by
  rw [quotient,taper_at_zero,one_pow,mul_one]
  exact le_add_of_nonneg_left (quotient_bounds j le_rfl zero_le_one).1

/-- The regularized inverse at the zero mode grows quadratically in the bandwidth. -/
theorem smooth_origin (d n j : ℕ) [NeZero d] [NeZero n] :
    ((2:ℝ)^j)^2 / 4 ≤ smooth (j+1) (point (0 : V n d)) := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hz : scaled (point (0 : V n d)) = 0 := by
    rw [scaled,band_point,waveVector_zero,dispersion_zero,zero_div]
  rw [smooth,hz,regular,taper_at_zero]
  simp only [one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
  refine (div_le_div_of_nonneg_right (quotient_zero_lower j) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  field_simp

/-- In dimensions below twice the power, exact quadrature forces at least
geometric growth of the regularized angular integral. -/
theorem powerMean_growth (hd : d < 2*p) (h : 0 < d) (j : ℕ) :
    (2:ℝ)^j ≤ (4*((d:ℝ)*p+1))^d * 4^p * powerMean d p (j+1) := by
  have : NeZero d := ⟨h.ne'⟩
  let n := cutoff (d*p) j
  have : NeZero n := ⟨(cutoff_pos _ _).ne'⟩
  have hn : 2^(j+1)*(d*p) < n :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ _)) (next_le _ _)
  have hs := pow_le_pow_left₀ (by positivity) (smooth_origin d n j) p
  have hr : ((2:ℝ)^j)^(2*p) / 4^p ≤ (n:ℝ)^d * powerMean d p (j+1) := by
    rw [pow_mul,← div_pow,powerMean_split hn]
    exact hs.trans (le_add_of_nonneg_right
      (sum_nonneg fun _ _ => pow_nonneg (smooth_nonneg _ _) _))
  have hu := (div_le_iff₀ (by positivity : (0:ℝ) < 4^p)).mp hr
  have he : (n:ℝ) = 4*((d:ℝ)*p+1)*2^j := by unfold n cutoff;push_cast;rfl
  rw [he,mul_pow] at hu
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((2:ℝ)^j)^d)
  rw [← pow_succ]
  refine (pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) hd).trans ?_
  exact hu.trans_eq (by ring)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
