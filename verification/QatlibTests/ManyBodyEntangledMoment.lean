/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.ManyBodyLearn21.GroundLearning.EntangledShadowMoments
import Mathlib.Tactic.NormNum

/-! The physical two-qubit Bell input consumes both actual Born moment bounds. -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace QatlibTests.ManyBodyEntangledMoment

open Qatlib.Papers.ManyBodyLearn21.GroundLearning
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open scoped Matrix.Norms.L2Operator

/-- Equal amplitudes of zero and three give the two-qubit Bell vector. -/
def bellVec : QState (Fin 4) :=
  fun i => if i = 0 ∨ i = 3 then (↑(Real.sqrt 2 / 2 : ℝ) : ℂ) else 0

/-- The two nonzero amplitudes have probability one half each. -/
theorem bell_normalized : Normalized bellVec := by
  norm_num [Normalized, bellVec, Fin.sum_univ_succ, abs_of_nonneg (Real.sqrt_nonneg (2 : ℝ)),
    div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- The Bell vector's outer product is a trace-one positive operator. -/
def bellDensity : Operator 4 := outerProduct bellVec

/-- The Bell projector is a physical input density for the full tensor Born law. -/
theorem bell_density : IsDensityOperator bellDensity := outerProduct_density bell_normalized

/-- The uncentered and centered matrix moments for the actual Bell-input law each have
Euclidean operator norm at most nine. -/
theorem bell_born_moment_bounds :
    ‖tensorBornSecondMoment 2 bellDensity bell_density‖ ≤ 9 ∧
      ‖tensorBornCenteredMoment 2 bellDensity bell_density‖ ≤ 9 :=
  ⟨(tensor_born_second_moment_norm_le 2 bellDensity bell_density).trans (by norm_num),
    (tensor_born_centered_moment_norm_le 2 bellDensity bell_density).trans (by norm_num)⟩

end QatlibTests.ManyBodyEntangledMoment
