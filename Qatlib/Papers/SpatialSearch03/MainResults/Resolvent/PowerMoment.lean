/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PowerSeriesTail
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.LowLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The finite moment and the singular constant at arbitrary integer order

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

/-- Finite nonzero-mode mean in (33), with side length n and N = n^d. -/
def latticePower (n d p : ℕ) [NeZero n] : ℝ :=
  (∑ v ∈ rest n d, (energy v)⁻¹ ^ p) / (n:ℝ)^d

/-- Constant in (39), with zero summand at the origin for positive p. -/
def powerConstant (d p : ℕ) : ℝ :=
  (∑' m : Frequency d, frequencyPower p m) / (2*π)^(2*p)

/-- The general definition agrees with the first lattice sum. -/
theorem latticePower_one (n d : ℕ) [NeZero n] : latticePower n d 1 = latSum1 n d := by
  simp only [latticePower,pow_one,mean_sum]
  exact mul_div_cancel_left₀ _ (volume_pos n d).ne'

/-- The general definition agrees with the second lattice sum. -/
theorem latticePower_two (n d : ℕ) [NeZero n] : latticePower n d 2 = latSum2 n d := by
  rw [latticePower,second_sum]
  exact mul_div_cancel_left₀ _ (volume_pos n d).ne'

/-- The previously computed singular second moment uses this normalization. -/
theorem powerConstant_two (d : ℕ) : powerConstant d 2 = secondConstant d := by
  rfl

/-- A single occupied frequency gives strict positivity of the limiting constant. -/
theorem powerConstant_pos (hd : d < 2*p) (hp : 0 < d) : 0 < powerConstant d p := by
  let m : Frequency d := fun _ => 1
  have hm : m ≠ 0 := by
    intro h
    have hh := congrFun h ⟨0,hp⟩
    simp [m] at hh
  have hl := (frequencyPower_summable hd).sum_le_tsum {m} (fun i _ => frequencyPower_nonneg p i)
  rw [sum_singleton] at hl
  have h : 0 < frequencySq m := zero_lt_one.trans_le (frequencySq_one hm)
  exact div_pos (lt_of_lt_of_le (by unfold frequencyPower; positivity) hl) (by positivity)

/-- Exact rewriting of the rescaled finite sum before passage to the limit. -/
theorem modeKernel_power [NeZero n] (hd : d < 2*p) :
    (∑' m : Frequency d, (modeKernel n m)^p) / (2*π)^(2*p) =
      latticePower n d p / (n:ℝ)^(2*p-d) := by
  have he : (n:ℝ)^d * (n:ℝ)^(2*p-d) = (n:ℝ)^(2*p) := by
    rw [← pow_add,Nat.add_sub_of_le hd.le]
  have hp : p ≠ 0 := by omega
  have hr := modeKernel_tsum n d (fun z => z^p) (zero_pow hp)
  rw [hr,latticePower]
  calc
    _ = (∑ v ∈ rest n d, (energy v)⁻¹ ^ p) / (n:ℝ)^(2*p) := by
      rw [sum_div,sum_div]
      refine sum_congr rfl fun v _ => ?_
      rw [pow_mul (2*π) 2 p,pow_mul (n:ℝ) 2 p,← div_pow,← div_pow]
      congr 1
      rw [show (2*π)^2 = 4*π^2 by ring,div_right_comm,div_self (by positivity : 4*π^2 ≠ 0)]
      simp only [one_mul,mul_inv_rev,div_eq_mul_inv]
    _ = _ := by rw [← he]; ring

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
