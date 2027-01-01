/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.NoisyTrajectory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Local gate selection with a certified finite objective deficit
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.PulseTolerance

open Matrix LocalSupport LocalFilter FilterScale
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.LocalSolver
  (score cross gate density normalizer normalizer_pos normalizer_eq error_sq inverse_bound)

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {H ρ σ : Matrix D D ℂ} {τ η : ℝ} {U : Matrix.unitaryGroup D ℂ}

/-- An additive guarantee on the real trace objective for an explicitly
selected unitary. The objective uses the unnormalized local cross matrix. -/
def Near (X : Matrix D D ℂ) (U : Matrix.unitaryGroup D ℂ) (η : ℝ) : Prop :=
  ∀ V : Matrix.unitaryGroup D ℂ, (V.val * X).trace.re - (U.val * X).trace.re ≤ η

omit [Nonempty D] in
theorem optimal (H ρ : Matrix D D ℂ) (τ : ℝ) (hη : 0 ≤ η) :
    Near (cross H τ ρ) (gate H τ ρ) η := by
  intro V
  exact (sub_nonpos.mpr (LocalSolver.score_le H τ ρ V)).trans hη

/-- Half the tolerance is spent on data acquisition and the same
amount on the score loss. Both terms include normalization stability. -/
theorem gap (hH : ‖H‖ ≤ 1) (ht : |τ| ≤ 1/2) (hη : 0 ≤ η)
    (hρ : traceDist ρ σ ≤ η/2) (hu : Near (cross H τ ρ) U (η/2))
    (V : Matrix.unitaryGroup D ℂ) :
    score H τ σ V - score H τ σ U ≤ 2*η*Real.exp (1/2) := by
  have h₁ := (abs_le.mp (LocalSolver.score_stability H τ ρ σ V)).1
  have h₂ := (abs_le.mp (LocalSolver.score_stability H τ ρ σ U)).2
  have he : score H τ ρ V - score H τ ρ U ≤ η/2 := hu V
  have hb : 1 ≤ Real.exp (1/2) := Real.one_le_exp_iff.mpr (by norm_num)
  linarith only [h₁,h₂,he,mul_le_mul_of_nonneg_right hρ (norm_nonneg (filterOp H τ)),
    mul_le_mul_of_nonneg_left (filter_norm hH ht) hη,mul_le_mul_of_nonneg_left hb hη,hη]

end Qatlib.Papers.QImagTime19.MainResults.PulseTolerance
