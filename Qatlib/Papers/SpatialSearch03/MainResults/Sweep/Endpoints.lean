/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.GroundLevel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exact localized endpoint and uniform-state comparison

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

open Matrix Qatlib.Foundations.PureStateMath.BornBridge

/-- At zero coupling all Fourier weights coincide. -/
theorem scale_zero (n d : ℕ) [NeZero n] :
    lengthScale n d 0 = Real.sqrt ((n:ℝ)^d) := by
  simp [lengthScale,kernel]

/-- At the end of the schedule the instantaneous ground vector is
literally the marked ket. -/
theorem ground_zero (w : V n d) : ground w 0 = Ket w := by
  apply modes_ext
  intro m
  rw [ground,synthesis_mode,profile,scale_zero]
  have he : Inner (mode m) (Ket w) = conj (mode m w) := by
    simp [Qatlib.Foundations.PureStateMath.Inner,Ket,dotProduct,mul_ite]
  rw [he,mode_apply]
  simp [kernel]

/-- The uniform state has only its zero-frequency coordinate. -/
theorem uniform_synthesis (w : V n d) :
    Uniform (V n d) = synthesis w (fun m => if m = 0 then 1 else 0) := by
  apply modes_ext
  intro m
  rw [← mode_zero,mode_orthogonal,synthesis_mode]
  by_cases hm : m = 0
  · simp [hm,zero_wave]
  · simp [hm]

/-- Exact Euclidean distance to the uniform input throughout the path. -/
theorem ground_distance_sq (w : V n d) (y : ℝ) :
    ‖toEuclidean_fromVec (ground w y - Uniform (V n d))‖^2 =
      2 * (1 - (lengthScale n d y)⁻¹) := by
  rw [ground,uniform_synthesis w,synthesis_sub,synthesis_norm_sq]
  have h (m : V n d) : (profile m y - (if m = 0 then 1 else 0))^2 =
      profile m y^2 + (if m = 0 then 1-2*(lengthScale n d y)⁻¹ else 0) := by
    by_cases hm : m = 0
    · subst m
      simp only [ite_true,profile,kernel_origin,one_div]
      ring
    · simp [hm]
  simp_rw [h]
  rw [sum_add_distrib,profile_sum_sq]
  simp
  ring

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
