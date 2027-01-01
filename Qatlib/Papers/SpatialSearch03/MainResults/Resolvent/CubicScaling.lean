/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.CubicPositive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The missing first-order shift in the dimension-three expansion (104)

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

/-- Coupling in (101) for N = n³. -/
def cubicCoupling (a : ℝ) (n : ℕ) := continuum 3 + a/n

/-- First correction in (104), evaluated at exactly the energy in (102). -/
def cubicProfile (a x : ℝ) (k : ℕ) :=
  continuum 3 * (k+1:ℝ) *
    (secular (cubicCoupling a (k+1)) (k+1) 3 (scaledLevel (k+1) (continuum 3) x) - 1)

theorem cubicCoupling_limit (a : ℝ) :
    Tendsto (cubicCoupling a) atTop (𝓝 (continuum 3)) := by
  have h := (tendsto_const_nhds (x:=continuum 3)).add
    (tendsto_const_div_atTop_nhds_zero_nat a)
  rwa [add_zero] at h

theorem cubicRatio_limit (a : ℝ) :
    Tendsto (fun n => continuum 3 / cubicCoupling a n) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=continuum 3)).div
    (cubicCoupling_limit a) continuum_three_pos.ne'
  rwa [div_self continuum_three_pos.ne'] at h

theorem cubic_detuning_eq (a : ℝ) (n : ℕ) [NeZero n] :
    scaledDetuning n 3 (cubicCoupling a n) = a + cubicOffset n := by
  have hn := NeZero.pos n
  rw [scaledDetuning,cubicCoupling,cubicOffset,finiteFirst_eq]
  field_simp
  ring

theorem cubicProfile_eq (a x : ℝ) (k : ℕ) (hg : 0 < cubicCoupling a (k+1))
    (hx : x < 0) :
    cubicProfile a x k = continuum 3 / cubicCoupling a (k+1) *
      (finiteResponse (k+1) 3 (continuum 3 / cubicCoupling a (k+1) * x) -
        (a + cubicOffset (k+1))) := by
  have hz := mul_neg_of_pos_of_neg (div_pos continuum_three_pos hg) hx
  have he : scaledLevel (k+1) (cubicCoupling a (k+1))
      (continuum 3 / cubicCoupling a (k+1)*x) = scaledLevel (k+1) (continuum 3) x := by
    unfold scaledLevel
    field_simp
  rw [← cubic_detuning_eq,finiteResponse_balance (k+1) 3 hg hz,he,cubicProfile]
  push_cast
  field_simp

/-- The normalized first-order correction in (104) differs from the printed
one by a strictly negative additive term independent of both arguments. -/
theorem cubic_profile_limit (a : ℝ) {x : ℝ} (hx : x < 0) :
    Tendsto (cubicProfile a x) atTop (𝓝 (limitResponse 3 x - (a+cubicCorrection))) := by
  have hr := cubicRatio_limit a
  have hh := hr.mul_const x
  rw [one_mul] at hh
  have ht := hr.mul ((finiteResponse_limit (by decide : 3 ≤ (3:ℕ)) hx hh).sub
    ((tendsto_const_nhds (x:=a)).add cubicOffset_limit))
  rw [one_mul] at ht
  refine (ht.comp (tendsto_add_atTop_nat 1)).congr' ?_
  filter_upwards [((cubicCoupling_limit a).comp (tendsto_add_atTop_nat 1)).eventually
    (Ioi_mem_nhds continuum_three_pos)] with k hk
  exact (cubicProfile_eq a x k hk hx).symm

/-- The discrepancy in the leading correction cannot be absorbed into an
error of smaller order than 1/n, even at a single fixed negative x. -/
theorem printed_cubic_profile_false (a : ℝ) {x : ℝ} (hx : x < 0) :
    ¬ Tendsto (cubicProfile a x) atTop (𝓝 (limitResponse 3 x - a)) := by
  intro h
  have he := tendsto_nhds_unique (cubic_profile_limit a hx) h
  linarith [cubicCorrection_pos]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
