/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PowerError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Logarithmic mesh transfer at the critical dimension

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

/-- The loss in converting the dyadic angular scale to the grid scale. -/
def powerLogBudget (d p : ℕ) :=
  powerBudget d p + logBudget d p + logCoefficient d p * Real.log (16 * ((d:ℝ)*p+1))

/-- The logarithmic coefficient from the exact even-dimensional ball volume
matches the normalization by log N in (41). -/
theorem logCoefficient_volume (d p n : ℕ) :
    logCoefficient d p * Real.log n =
      Real.log ((n:ℝ)^d) / ((4*π)^p * (p.factorial : ℝ)) := by
  rw [Real.log_pow]
  unfold logCoefficient ballFactor radialFactor
  have ht : 0 < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have := Real.pi_pos
  rw [inv_pow,mul_pow,mul_pow,← pow_mul,mul_comm 2 p,pow_mul π p 2]
  field_simp

/-- The period lies between the dyadic Fourier width and the upper cutoff.
Taking logarithms therefore changes the radial main term by a bounded amount. -/
theorem power_log_transfer [NeZero n] [NeZero d] (hd : d = 2*p)
    (hn : 16*(d*p+1) ≤ n) {j : ℕ} (h : 2^j*(d*p) < n) (hu : n ≤ cutoff (d*p) j) :
    |latticePower n d p - logCoefficient d p * Real.log n| ≤ powerLogBudget d p := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hd' := NeZero.pos d
  have hq : 0 < p := by omega
  have hh : (n:ℝ) ≤ 4*((d:ℝ)*p+1) * 2^j := by unfold cutoff at hu;exact_mod_cast hu
  have hl : 16*((d:ℝ)*p+1) ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 4 ≤ (2:ℝ)^j := by
    by_contra! h'
    linarith [mul_lt_mul_of_pos_left h' (by positivity : (0:ℝ) < 4*((d:ℝ)*p+1))]
  have hk : 2^j ≤ n := (Nat.le_mul_of_pos_right _ (Nat.mul_pos hd' hq)).trans h.le
  have hz : (2:ℝ)^j ≤ (n:ℝ) := by exact_mod_cast hk
  have ha : 0 < (2:ℝ)^j / 4 := by positivity
  have hL : |Real.log ((2:ℝ)^j / 4) - Real.log n| ≤ Real.log (16*((d:ℝ)*p+1)) := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
      (Real.log_le_log ha (by linarith))),← Real.log_div hn'.ne' ha.ne']
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ ha]
    linarith
  have he := mul_le_mul_of_nonneg_left hL (logCoefficient_nonneg d p)
  rw [← abs_of_nonneg (logCoefficient_nonneg d p),← abs_mul,
    abs_of_nonneg (logCoefficient_nonneg d p),mul_sub] at he
  have hm := power_grid_error hq hd.ge h hu
  rw [show d - 2*p = 0 by omega,pow_zero,one_mul,powerMean] at hm
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  obtain ⟨h₃,h₄⟩ := abs_le.mp (annular_mean hd hp)
  obtain ⟨h₅,h₆⟩ := abs_le.mp hm
  unfold powerLogBudget
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Formula (41) for every positive integer order. The additive bound is
independent of the side length. -/
theorem marginal_moment_law [NeZero n] (hp : 0 < p) (hd : d = 2*p)
    (hn : 16*(d*p+1) ≤ n) :
    |latticePower n d p - Real.log ((n:ℝ)^d) / ((4*π)^p * (p.factorial : ℝ))| ≤
      powerLogBudget d p := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨j,h,hu⟩ := choose_power (d:=d) (p:=p) (n:=n) (by omega)
  rw [← logCoefficient_volume]
  exact power_log_transfer hd hn h hu

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
