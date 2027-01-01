/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Ambient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Bounded and logarithmic second moments in the two supercritical regimes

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

theorem ambient_high (hn : 1 < n) (hd : 5 ≤ d) : Ambient n d 1 (bound d) := by
  have hd' : 0 < d := by omega
  have : NeZero d := ⟨hd'.ne'⟩
  obtain ⟨ha,hb⟩ := first_range hn (show 4 ≤ d by omega)
  have ht := Nat.cast_nonneg (α := ℝ) d
  have hu := (show (0 : ℝ) ≤ 3^d by positivity)
  have hv := (show (0 : ℝ) ≤ 3^(d+1) by positivity)
  refine ⟨bound_ge d,le_rfl,ha,hb,?_,?_⟩
  · have h : 32 * (d : ℝ)^2 ≤ bound d := by
      unfold bound
      linarith [logFactor_pos]
    refine le_trans ?_ (mul_le_mul h (second_floor hn hd') (by positivity)
      (zero_le_one.trans (bound_ge d)))
    exact le_of_eq (by field_simp; ring)
  · rw [mul_one]
    unfold bound
    linarith [latSum2_le (d := d) (NeZero.pos n) hd,logFactor_pos,sq_nonneg (d : ℝ)]

theorem ambient_four (hn : 1 < n) (hl : 1 ≤ Real.log n) :
    Ambient n 4 (Real.log ((n : ℝ)^4)) (bound 4) := by
  obtain ⟨ha,hb⟩ := first_range hn (show 4 ≤ 4 by decide)
  have hu := latSum2_le_log (NeZero.pos n)
  have hp := logFactor_pos
  have hm : 4 * logFactor ≤ bound 4 := by unfold bound;norm_num
  have hd : 1 ≤ bound 4 := bound_ge _
  rw [Real.log_pow,Nat.cast_ofNat]
  refine ⟨hd,by linarith,ha,hb,?_,?_⟩
  · have he := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hp).mp (log_le_latSum2 n)) (show (0:ℝ) ≤ 4 by norm_num)
    linarith [mul_le_mul_of_nonneg_right hm (latSum2_pos hn (by decide : 0 < 4)).le]
  · linarith [mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ Real.log n)]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
