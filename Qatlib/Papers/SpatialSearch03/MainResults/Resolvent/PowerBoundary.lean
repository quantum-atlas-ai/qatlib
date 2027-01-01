/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PowerOrigin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Sharp continuum integrability criterion and logarithmic divergence

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

open MeasureTheory

/-- A finite integral would bound every regularized angular mean. -/
theorem powerMean_le_integral [NeZero d]
    (hi : Integrable (fun z => (band z)⁻¹ ^ p) (angular d)) (j : ℕ) :
    powerMean d p j ≤ powerIntegral d p := by
  apply integral_mono_ae (smooth_power_integrable d p j) hi
  filter_upwards [band_ae_pos d] with z hz
  exact pow_le_pow_left₀ (smooth_nonneg _ _)
    (ge_of_tendsto (smooth_limit hz) ((eventually_ge_atTop j).mono
      (fun _ h => smooth_mono hz h))) _

/-- At the critical dimension the regularized truncations grow linearly
in the dyadic index, which is logarithmic growth in the bandwidth. -/
theorem powerMean_log [NeZero d] (hd : d = 2*p) (j : ℕ) :
    |powerMean d p (j+2) - j * (logCoefficient d p * Real.log 2)| ≤ logBudget d p := by
  have hj : 4 ≤ (2:ℝ)^(j+2) := by
    rw [pow_add]
    linarith [one_le_pow₀ (n:=j) (by norm_num : (1:ℝ) ≤ 2)]
  have ht := annular_mean hd hj
  rw [pow_add,show (2:ℝ)^2 = 4 by norm_num,mul_div_cancel_right₀ _ (by norm_num),
    Real.log_pow,mul_left_comm] at ht
  exact ht

/-- For positive dimension and order, the convergence threshold in (35)
is necessary as well as sufficient. -/
theorem power_integrable_iff (hd : 0 < d) (hp : 0 < p) :
    Integrable (fun z => (band z)⁻¹ ^ p) (angular d) ↔ 2*p < d := by
  have : NeZero d := ⟨hd.ne'⟩
  refine ⟨fun hi => ?_,power_integrable hp⟩
  by_contra! h
  rcases h.eq_or_lt with h|h
  · have hg : 0 < logCoefficient d p * Real.log 2 := by
      have hb := ballFactor_pos p
      have hx : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
      have hy := Real.log_pos (by norm_num : (1:ℝ) < 2)
      unfold logCoefficient radialFactor
      positivity
    obtain ⟨j,hj⟩ := exists_nat_gt ((powerIntegral d p + logBudget d p) /
      (logCoefficient d p * Real.log 2))
    linarith [(div_lt_iff₀ hg).mp hj,(abs_le.mp (powerMean_log h j)).1,
      powerMean_le_integral hi (j+2)]
  · obtain ⟨j,hj⟩ := exists_nat_gt ((4*((d:ℝ)*p+1))^d * 4^p * powerIntegral d p)
    have hl : (j:ℝ) < 2^j := by exact_mod_cast Nat.lt_two_pow_self (n:=j)
    have hu := (powerMean_growth h hd j).trans
      (mul_le_mul_of_nonneg_left (powerMean_le_integral hi (j+1)) (by positivity))
    exact (hj.trans hl).not_ge hu

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
