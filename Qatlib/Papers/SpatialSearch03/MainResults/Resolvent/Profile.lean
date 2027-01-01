/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Probability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparing the natural walk scale with the volume and logarithm

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix Claims
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


variable {γ B D g : ℝ}

/-- Parameter bounds separating the walk scale from dimension-dependent constants. -/
structure Profile (n d : ℕ) [NeZero n] (γ g D : ℝ) : Prop where
  c : 1 ≤ D
  gpos : 1 ≤ g
  rate_lo : 1 ≤ D * γ
  rate_hi : γ ≤ D
  moment_lo : g ≤ D * latSum2 n d
  moment_hi : latSum2 n d ≤ D * g

/-- The target physical time scale is √N above dimension four and √(N log N)
in dimension four. -/
def clock (n d : ℕ) (g : ℝ) := Real.sqrt ((n : ℝ)^d * g)

theorem Profile.Dpos (p : Profile n d γ g D) : 0 < D := zero_lt_one.trans_le p.c

theorem Profile.clock_pos (p : Profile n d γ g D) : 0 < clock n d g :=
  Real.sqrt_pos.mpr (mul_pos (volume_pos n d) (zero_lt_one.trans_le p.gpos))

theorem Profile.low_clock (p : Profile n d γ g D) :
    clock n d g ≤ D * width n d := by
  have hn := volume_pos n d
  have h1 : 0 ≤ latSum2 n d := nonneg_of_mul_nonneg_right
    ((zero_le_one.trans p.gpos).trans p.moment_lo) p.Dpos
  apply le_of_sq_le_sq _ (mul_nonneg p.Dpos.le (show 0 ≤ width n d from Real.sqrt_nonneg _))
  rw [clock,Real.sq_sqrt (mul_nonneg hn.le (zero_le_one.trans p.gpos)),mul_pow,width_sq_volume,
    mul_left_comm (D^2)]
  apply mul_le_mul_of_nonneg_left _ hn.le
  exact p.moment_lo.trans (mul_le_mul_of_nonneg_right (by nlinarith [p.c] : D ≤ D^2) h1)

theorem Profile.high_clock (p : Profile n d γ g D) :
    width n d ≤ D * clock n d g := by
  have hn := volume_pos n d
  apply le_of_sq_le_sq _ (mul_nonneg p.Dpos.le p.clock_pos.le)
  rw [width_sq_volume,mul_pow,clock,
    Real.sq_sqrt (mul_nonneg hn.le (zero_le_one.trans p.gpos)),mul_left_comm (D^2)]
  exact mul_le_mul_of_nonneg_left
    (p.moment_hi.trans (mul_le_mul_of_nonneg_right (by nlinarith [p.c] : D ≤ D^2)
      (zero_le_one.trans p.gpos))) hn.le

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
