/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.ShiftEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# First and centered second differences of the dispersion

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

/-- The first difference grows at most linearly in the integer radius.
The bound holds also on a periodic face of the grid. -/
theorem fine_increment (hn : 0 < n) {m : Frequency d} (hm : m ≠ 0) (p : HalfPair d) :
    |fineEnergy n m p - scaledEnergy n m| ≤
      (5*d*π^2) * Real.sqrt (frequencySq m) := by
  have hs : 1 ≤ Real.sqrt (frequencySq m) :=
    Real.le_sqrt_of_sq_le (by simpa using frequencySq_one hm)
  rw [component_fine,component_coarse,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin d, 5*π^2 * Real.sqrt (frequencySq m) := by
      refine sum_le_sum fun i _ => ?_
      have he : |(halfStep p i:ℝ)| ≤ 1 := by exact_mod_cast halfStep_le p i
      have hi : |(m i:ℝ)| ≤ Real.sqrt (frequencySq m) :=
        Real.le_sqrt_of_sq_le (by rw [sq_abs];exact frequencySq_coord m i)
      refine (component_change hn _ he).trans ?_
      rw [abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
      have hh : 1 + 2*(2*|(m i:ℝ)|) ≤ 5*Real.sqrt (frequencySq m) := by linarith
      linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg π)]
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring

/-- Pairing opposite shifts makes the second difference bounded independently
of the index. Both the cosine shifts and normalization are exact. -/
theorem fine_second_difference (hn : 0 < n) (m : Frequency d) (p : HalfPair d) :
    |fineEnergy n m p + fineEnergy n m p.swap - 2 * scaledEnergy n m| ≤
      2*d*π^2 := by
  rw [component_fine,component_fine,component_coarse,← sum_add_distrib,
    mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin d, 2*π^2 := by
      refine sum_le_sum fun i _ => ?_
      rw [halfStep_swap,Int.cast_neg,← sub_eq_add_neg]
      exact component_pair hn _ (by exact_mod_cast halfStep_le p i)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring

/-- Specialization of the first difference to a bound on its square. -/
theorem fine_difference_sq (hn : 0 < n) {m : Frequency d} (hm : m ≠ 0) (p : HalfPair d) :
    (fineEnergy n m p - scaledEnergy n m)^2 ≤ (5*d*π^2)^2 * frequencySq m := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (fine_increment hn hm p) 2
  rwa [sq_abs,mul_pow,Real.sq_sqrt (frequencySq_nonneg _)] at h

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
