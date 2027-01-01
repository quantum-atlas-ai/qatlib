/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.TestInequality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A box of low frequencies forces a quadratic time scale in the side length

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

/-- A test supported on a positive box of radius r. -/
def boxTest (n d r : ℕ) (m : V n d) : ℝ :=
  if m ∈ positiveBox n d r then 1 else 0

/-- The fixed geometric constant in the box energy upper bound. -/
def boxConstant (d r : ℕ) : ℝ := d * (4*Real.pi^2*(r:ℝ)^2)

/-- Squared size of the box test. -/
theorem boxTest_sq (d : ℕ) {r : ℕ} (hr : r ≤ n) :
    ∑ m, boxTest n d r m ^ 2 = (r:ℝ)^d := by
  simp only [boxTest,ite_pow,one_pow,zero_pow (by decide : (2:ℕ) ≠ 0)]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,positiveBox_card d hr,
    nsmul_eq_mul,mul_one,Nat.cast_pow]

/-- The endpoint error of the box test costs at most one. -/
theorem boxTest_cap (n d r : ℕ) (m : V n d) : |boxTest n d r m| ≤ 1 := by
  unfold boxTest
  split <;> norm_num

/-- The largest kinetic multiplier is of order n⁻² at fixed r. -/
theorem boxTest_energy {r : ℕ} (hr : r ≤ n) (m : V n d) :
    |boxTest n d r m * energy m| ≤ boxConstant d r/(n:ℝ)^2 := by
  by_cases hm : m ∈ positiveBox n d r
  · rw [boxTest,ite_eq_left hm,one_mul,abs_of_nonneg (energy_nonneg m)]
    apply (box_energy hr hm).trans
    have hu : ((r-1:ℕ):ℝ)^2 ≤ (r:ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Nat.sub_le r 1)) 2
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu
      (by positivity : 0 ≤ 4*Real.pi^2/(n:ℝ)^2)) (Nat.cast_nonneg d)).trans_eq ?_
    unfold boxConstant
    ring
  · rw [boxTest,ite_eq_right hm,zero_mul,abs_zero]
    unfold boxConstant
    positivity

/-- Pick one finite box depending only on the desired success.
This estimate works for every positive spatial dimension. -/
theorem test_radius (hd : 0 < d) {p : ℝ} (hp : 0 < p) :
    ∃ r : ℕ, 0 < r ∧ 3 ≤ Real.sqrt ((r:ℝ)^d)*(p/16) := by
  obtain ⟨r,hr⟩ := exists_nat_gt ((48/p)^2+1)
  have hr1 : 1 ≤ (r:ℝ) := by linarith [sq_nonneg (48/p)]
  have hx : 48/p ≤ Real.sqrt ((r:ℝ)^d) := Real.le_sqrt_of_sq_le
    ((by linarith : (48/p)^2 ≤ (r:ℝ)).trans (le_self_pow₀ hr1 hd.ne'))
  refine ⟨r,by exact_mod_cast hr1,?_⟩
  linarith [(div_le_iff₀ hp).mp hx]

/-- The box test gives a lower bound for every continuous nonincreasing
schedule without an upper bound on its initial hopping strength. -/
theorem box_lower [NeZero d] (w : V n d) {γ : ℝ → ℝ} (h : Continuous γ)
    {p R t : ℝ} (ht : 0 ≤ t) (hm : AntitoneOn γ (Set.Icc 0 t)) (hend : 0 ≤ γ t)
    (hp : 0 < p) (hn : 4 ≤ p*(n:ℝ)^d) (hh : p ≤ hit w γ t)
    (hr : 4*ThetaSums.latSum1 n d ≤ R) (hR : 0 < R) (hs : 4*(n:ℝ)^2 ≤ p * (R*(n:ℝ)^d))
    {r : ℕ} (hb : r ≤ n) (hx : 3 ≤ Real.sqrt ((r:ℝ)^d)*(p/16)) :
    (n:ℝ)^2 ≤ R*boxConstant d r*t := by
  have hu := test_monotone w h ht hm hend hp hn hh hr hR hs
    (by unfold boxConstant; positivity) (boxTest_energy hb) zero_le_one (boxTest_cap n d r)
  rw [boxTest_sq d hb,← mul_div_assoc R,div_mul_eq_mul_div] at hu
  have h1 : 1 ≤ R*boxConstant d r*t/(n:ℝ)^2 := by linarith
  rwa [one_le_div (volume_pos n 2)] at h1

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
