/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BddNormSDP12.MainResults.SourceComplexity

@[expose] public section

/-! The trace bound on a Choi dual optimum in [Watrous2013], Section 4. -/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.SdpDuality.StrongDuality
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator

namespace Qatlib.Papers.BddNormSDP12.MainResults

/-- The Choi program has a dual optimum whose full block trace is at most
the bound printed in Section 4 of [Watrous2013]. -/
theorem choi_optimum_trace {D E : ℕ} (hD : 0 < D)
    (T : Operator D →ₗ[ℂ] Operator E) :
    ∃ (α a b : ℝ) (Y W : HermitianMat (Fin E × Fin D) ℂ),
      (diamondProgram T).DualFeasible (diamondDualData a b Y W) ∧
      IsGLB (diamondProgram T).dualValues α ∧
      (diamondProgram T).dualScore (diamondDualData a b Y W) = α ∧
      a + b + Y.trace + W.trace ≤ 2 * ‖MatrixMap.choi_matrix T‖ * D * E := by
  obtain ⟨α, _, y, _, _, hy, _, hopt, _, hs, _, hα, _⟩ :=
    diamondProgram_bounded_optimizers hD T
  let a := (WithLp.ofLp (WithLp.ofLp y).1).1
  let b := (WithLp.ofLp (WithLp.ofLp y).1).2
  let Y := (WithLp.ofLp (WithLp.ofLp y).2).1
  let W := (WithLp.ofLp (WithLp.ofLp y).2).2
  have heq : y = diamondDualData a b Y W := rfl
  rw [heq] at hy hs
  refine ⟨α, a, b, Y, W, hy, hopt, hs, ?_⟩
  obtain ⟨_, _, _, _, hY, hW⟩ := diamondProgram_dual_size_data hD T hy
  rw [diamondProgram_dualScore] at hs
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  calc
    a + b + Y.trace + W.trace ≤ (D + 1 : ℝ) * α := by nlinarith
    _ ≤ (D + 1 : ℝ) * (E * ‖MatrixMap.choi_matrix T‖) :=
      mul_le_mul_of_nonneg_left hα (by positivity)
    _ ≤ 2 * ‖MatrixMap.choi_matrix T‖ * D * E := by
      have h := mul_le_mul_of_nonneg_right (by linarith : (D + 1 : ℝ) ≤ 2 * D)
        (show 0 ≤ (E : ℝ) * ‖MatrixMap.choi_matrix T‖ by positivity)
      linarith only [h]

end Qatlib.Papers.BddNormSDP12.MainResults
