/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.StateDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Physical norm bounds on the correction and its variation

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

open Qatlib.Foundations.PureStateMath.BornBridge

/-- A single dimension-dependent constant for the physical correction
and for the norm of its parameter derivative. -/
def pathBound (d : ℕ) := 16*energyCap d*slopeCap d^2

/-- The comparison constant is nonzero even for trivial lattices. -/
theorem pathBound_pos (d : ℕ) : 0 < pathBound d := by
  have hx := energyCap_ge d
  have hy := slopeCap_ge d
  unfold pathBound
  positivity

/-- The first-order correction grows at most linearly in y, with constants
independent of the volume and the marked vertex. -/
theorem correction_norm (w : V n d) (hy : 0 ≤ y) :
    ‖toEuclidean_fromVec (correction w y)‖ ≤ pathBound d * (1+y) := by
  have hx := energyCap_ge d
  have hs := slopeCap_ge d
  have ha : 2*energyCap d*slopeCap d ≤ pathBound d := by
    unfold pathBound
    have hb := mul_le_mul_of_nonneg_left
      (le_self_pow₀ hs (by decide : (2:ℕ) ≠ 0)) (by positivity : 0 ≤ energyCap d)
    linarith [mul_nonneg (by positivity : 0 ≤ energyCap d) (sq_nonneg (slopeCap d))]
  have hc := pathBound_pos d
  refine synthesis_bound (y:=y) w _ (by positivity) fun m => ?_
  exact (transport_bound m hy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha (by positivity)) (profile_pos m y).le)

/-- Volume-independent control of the derivative in the original Hilbert norm. -/
theorem correctionSlope_norm (w : V n d) (hy : 0 ≤ y) :
    ‖toEuclidean_fromVec (correctionSlope w y)‖ ≤ pathBound d :=
  synthesis_bound (y:=y) w _ (pathBound_pos d).le (fun m => transportSlope_bound m hy)

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
