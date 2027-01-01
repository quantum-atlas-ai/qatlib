/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.ReturnVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A recurrence for the even moments with a variance remainder

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

open MeasureTheory

/-- The normalized symbol changes only through the chosen coordinate. -/
theorem walkSymbol_along (i : Fin d) :
    AlongAxis i walkSymbol (fun z => -sinePair i z / (2*d)) := by
  have he (z : Torus d) : axisSum univ z =
      cosinePair i z + axisSum (univ.erase i) z := by
    unfold axisSum
    exact (add_sum_erase univ (fun j => cosinePair j z) (mem_univ i)).symm
  intro z t
  simp only [walkSymbol,he,axisSum_fixed (notMem_erase i univ)]
  exact ((cosinePair_derivative i z t).add_const _).div_const _

/-- The gradient norm of the cosine sum is controlled by the variance.
This identity uses each sine and cosine pair before taking the mean. -/
theorem sinePair_sum [NeZero d] (z : Torus d) :
    ∑ i, sinePair i z ^ 2 = 4*d*(1 - walkSquare z - walkVariance z) := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have h := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun i _ => pair_radius i z)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [walkVariance,sub_sub_eq_add_sub,mul_sub,mul_div_cancel₀ _ (by positivity)]
  linarith

/-- A single directional derivative used to count returns. -/
def slopeTerm (i : Fin d) (k : ℕ) (z : Torus d) :=
  cosinePair i z * walkSymbol z ^ (2*k+1) -
    (2*(k:ℝ)+1) / (2*d) * sinePair i z ^ 2 * walkSquare z ^ k

/-- The directional contribution is continuous. -/
theorem slopeTerm_continuous (i : Fin d) (k : ℕ) : Continuous (slopeTerm i k) :=
  ((cosinePair_continuous i).mul ((walkSymbol_continuous d).pow _)).sub
    ((continuous_const.mul ((sinePair_continuous i).pow _)).mul ((walkSquare_continuous d).pow k))

/-- The kth angular moment obeys the coordinate integration-by-parts equation. -/
theorem slopeTerm_mean (i : Fin d) (k : ℕ) :
    ∫ z, slopeTerm i k z ∂angular d = 0 := by
  have h : AlongAxis i (fun z => sinePair i z * walkSymbol z ^ (2*k+1)) (slopeTerm i k) := by
    intro z t
    have ha := ((sinePair_derivative i).product ((walkSymbol_along i).power (2*k+1))) z t
    convert ha using 1
    rw [slopeTerm,walkSquare,← pow_mul,Nat.add_sub_cancel]
    push_cast
    ring
  exact h.zero_mean ((sinePair_continuous i).mul ((walkSymbol_continuous d).pow _))
    (slopeTerm_continuous i k)

/-- Summing the directional derivatives yields the scalar identity underlying
the upper and lower estimates for the return series. -/
theorem slopeTerm_sum [NeZero d] (k : ℕ) (z : Torus d) :
    ∑ i, slopeTerm i k z =
      2 * (d * walkSquare z ^ (k+1) - (2*(k:ℝ)+1) *
        (walkSquare z^k - walkSquare z^(k+1) - walkSquare z^k * walkVariance z)) := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  unfold slopeTerm
  rw [sum_sub_distrib,← sum_mul,pair_sum,← sum_mul,← mul_sum,sinePair_sum,
    pow_succ (walkSquare z) k,walkSquare,← pow_mul,pow_succ]
  field_simp
  ring

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
