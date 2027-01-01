/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.CriticalWindow
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.FineCenter
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The detuning exponent in (78) tested inside the marginal window

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}

open Real

/-- A sequence of couplings below the critical value. The box has side
k² and the detuning is precisely N^(−1/2). -/
def testRate (k : ℕ) := continuum 4 - ((k:ℝ)^4)⁻¹

theorem testRate_bounds {k : ℕ} (hk : 4 ≤ k) :
    (1:ℝ)/64 ≤ testRate k ∧ testRate k < continuum 4 := by
  have hp : 4 ≤ (k:ℝ) := by exact_mod_cast hk
  have hq : 0 < (k:ℝ) := by linarith
  have he := inv_anti₀ (by norm_num : (0:ℝ) < 4^4)
    (pow_le_pow_left₀ (by norm_num) hp 4)
  have ht := continuum_floor 4 (by decide)
  norm_num at ht he
  unfold testRate
  exact ⟨by linarith,sub_lt_self _ (by positivity)⟩

theorem test_log {k : ℕ} (hk : 4 ≤ k) :
    1 ≤ Real.log (((k^2:ℕ):ℝ)^4) ∧ Real.log (((k^2:ℕ):ℝ)^4) ≤ 8*k := by
  have hp : 4 ≤ (k:ℝ) := by exact_mod_cast hk
  have hq : 0 < (k:ℝ) := by linarith
  have ht : 1 ≤ Real.log k := (le_log_iff_exp_le hq).mpr (by linarith [exp_one_lt_three])
  rw [Nat.cast_pow,log_pow,log_pow,Nat.cast_ofNat,Nat.cast_ofNat]
  constructor <;> linarith [Real.log_le_sub_one_of_pos hq]

theorem test_window {k : ℕ} (hk : 4 ≤ k) :
    |testRate k - continuum 4| ≤ 1 * Real.sqrt
      (Real.log (((k^2:ℕ):ℝ)^4) / ((k^2:ℕ):ℝ)^4) := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  rw [one_mul]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,testRate,sub_right_comm,sub_self,zero_sub,neg_sq,
    div_eq_mul_inv,Nat.cast_pow]
  have h : (((k:ℝ)^4)⁻¹)^2 = (((k:ℝ)^2)^4)⁻¹ := by field_simp
  rw [h]
  exact le_mul_of_one_le_left (by positivity) (by simpa using (test_log hk).1)

/-- At ε = 1/3 the denominator in (78) would scale as k. -/
theorem test_denominator {k : ℕ} (hk : 0 < k) :
    Real.sqrt (((k^2:ℕ):ℝ)^4) * (continuum 4 - testRate k) ^ ((1:ℝ)/(1+1/3)) =
      (k:ℝ) := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have h : ((k:ℝ)^4) ^ ((1:ℝ)/(1+1/3)) = (k:ℝ)^3 := by
    rw [← Real.rpow_natCast_mul hp.le,show ((4:ℕ):ℝ) * (1/(1+1/3)) = ((3:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
  rw [testRate,sub_sub_cancel,Real.inv_rpow (by positivity),h,Nat.cast_pow,
    show ((k:ℝ)^2)^4 = ((k:ℝ)^4)^2 by ring,Real.sqrt_sq (by positivity)]
  field_simp

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
