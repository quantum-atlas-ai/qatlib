/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSDPsolver17.MainResults.UpperBound.RatioError
public import Qatlib.Concepts.Operator.Functions.MatrixExpTrace.GibbsNorm
import Qatlib.Concepts.Optimization.Semidefinite.MatrixWeights.WeightsCore
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public section

/-!
# From Gibbs trace estimates to expectation estimates

Corollary 8 of [Quantum SDP-Solvers: Better upper and lower bounds](https://arxiv.org/abs/1705.01843v4)
combines two relative trace estimates. The spectral norm bound on the observable and positivity of
the actual matrix Gibbs weight provide the hypotheses of the scalar ratio lemma.
-/

open Qatlib.Foundations.PureStateMath
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace Qatlib.Papers.QSDPsolver17.MainResults

open Qatlib.Concepts.MatrixExpTrace.GibbsNorm
open Qatlib.Concepts.MatrixWeights.WeightsCore
open Qatlib.Papers.QSDPsolver17.MainResults.UpperBound

/-- Taking the trace against a positive weight sends a self-adjoint contraction to
a real value of magnitude at most the trace of the weight. -/
theorem abs_weighted_trace_le {D : ℕ} (W A : Operator D)
    (hW : W.PosSemidef) (hA : IsSelfAdjoint A) (hAnorm : ‖A‖ ≤ 1) :
    |(A * W).trace.re| ≤ W.trace.re := by
  have hs : algebraMap ℝ (Operator D) ‖A‖ ≤ 1 := by
    simpa only [Algebra.algebraMap_eq_smul_one, one_smul] using
      smul_le_smul_of_nonneg_right hAnorm (zero_le_one : (0 : Operator D) ≤ 1)
  have hlo : -(1 : Operator D) ≤ A :=
    (neg_le_neg hs).trans (IsSelfAdjoint.neg_algebraMap_norm_le_self A hA)
  have hhi : A ≤ (1 : Operator D) := (IsSelfAdjoint.le_algebraMap_norm_self A hA).trans hs
  rw [Matrix.trace_mul_comm]
  refine abs_le.mpr ⟨?_, ?_⟩
  · simpa only [mul_neg, mul_one, Matrix.trace_neg, Complex.neg_re] using
      mmw_trace_mul_mono D W (-1) A hW hlo
  · simpa only [mul_one] using mmw_trace_mul_mono D W A 1 hW hhi

/-- Relative estimates of the two Gibbs traces give the additive estimate of
the normalized Gibbs expectation in Corollary 8. -/
theorem gibbs_trace_ratio_error {D : ℕ} (hD : 0 < D) (H A : Operator D)
    (hH : H.IsHermitian) (hA : IsSelfAdjoint A) (hAnorm : ‖A‖ ≤ 1)
    {θ Qhat Phat : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    let W := NormedSpace.exp (-H)
    let z := W.trace.re
    let a := (A * W).trace.re
    |z / 4 - Qhat| ≤ (z / 4) * (θ / 9) →
    |(z + a / 2) / 4 - Phat| ≤ ((z + a / 2) / 4) * (θ / 9) →
    |2 * Phat / Qhat - 2 - a / z| ≤ θ := by
  intro W z a hQ hP
  let _ : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  have hpositive : 0 < z := exp_trace_re_pos (-H) hH.neg
  have hweight : |a| ≤ z := abs_weighted_trace_le W A (exp_posSemidef (-H) hH.neg) hA hAnorm
  exact cor8_trace_ratio hθ₀ hθ₁ hpositive hweight hQ hP

end Qatlib.Papers.QSDPsolver17.MainResults
