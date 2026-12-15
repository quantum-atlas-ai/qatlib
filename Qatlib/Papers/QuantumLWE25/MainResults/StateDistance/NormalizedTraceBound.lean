/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumLWE25.MainResults.SourceModel
public import Qatlib.Concepts.Circuit.Measurement.MbqcFlow.FlowDecision.PureStateOverlap
public import Mathlib.Analysis.Normed.Module.Normalize

@[expose] public section

/-!
# Trace distance after normalizing approximate states

[ChenHuLiuLuoTu2025], Lemma 26, turns a Euclidean approximation to a nonzero
amplitude vector into a trace-distance guarantee for normalized pure states.
The bound below is uniform over finite index types. Both input vectors must be
nonzero so that both normalized vectors represent physical states.

[arXiv:2310.00644v2](https://arxiv.org/abs/2310.00644v2)
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QuantumLWE25.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct)
open Qatlib.Papers.QuantumLWE25.MainResults (traceDistance)
open scoped InnerProductSpace

/-- Normalizing two nonzero vectors incurs trace-distance error at most twice their
Euclidean separation divided by a positive lower bound on the first vector's norm. -/
theorem trace_distance_normalize_le {I : Type} [Fintype I] [DecidableEq I]
    (x y : EuclideanSpace ℂ I) {μ ε : ℝ} (hμ : 0 < μ) (hx : μ ≤ ‖x‖)
    (hy : y ≠ 0) (hxy : ‖x - y‖ ≤ ε) :
    traceDistance (outerProduct (WithLp.ofLp (NormedSpace.normalize x)))
      (outerProduct (WithLp.ofLp (NormedSpace.normalize y))) ≤ 2 * ε / μ := by
  have hx0 : 0 < ‖x‖ := hμ.trans_le hx
  let u := NormedSpace.normalize x
  let v := NormedSpace.normalize y
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize (norm_pos_iff.mp hx0)
  have hv : ‖v‖ = 1 := NormedSpace.norm_normalize hy
  have hscaled : (‖y‖ / ‖x‖) • v = ‖x‖⁻¹ • y := by
    rw [div_eq_inv_mul, ← smul_smul, NormedSpace.norm_smul_normalize]
  have hdecomp : u - v = ‖x‖⁻¹ • (x - y) + (‖y‖ / ‖x‖ - 1) • v := by
    rw [smul_sub, sub_smul, one_smul, hscaled]
    change u - v = u - ‖x‖⁻¹ • y + (‖x‖⁻¹ • y - v)
    abel
  have hnorm : ‖u - v‖ ≤ 2 * ε / μ := by
    have hreverse : |‖x‖ - ‖y‖| ≤ ε := (abs_norm_sub_norm_le x y).trans hxy
    calc
      ‖u - v‖ ≤ ‖‖x‖⁻¹ • (x - y)‖ + ‖(‖y‖ / ‖x‖ - 1) • v‖ :=
        hdecomp ▸ norm_add_le _ _
      _ = (‖x - y‖ + |‖x‖ - ‖y‖|) / ‖x‖ := by
        rw [norm_smul, norm_smul, hv, mul_one, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_inv, abs_of_pos hx0, ← div_self hx0.ne',
          ← sub_div, abs_div, abs_of_pos hx0, abs_sub_comm]
        ring
      _ ≤ 2 * ε / μ := by
        calc
          _ ≤ (2 * ε) / ‖x‖ := div_le_div_of_nonneg_right (by linarith) hx0.le
          _ ≤ _ := div_le_div_of_nonneg_left (by linarith [norm_nonneg (x - y)]) hμ hx
  have normalized (z : EuclideanSpace ℂ I) (hz : ‖z‖ = 1) :
      Normalized (WithLp.ofLp z) := by
    unfold Normalized
    rw [← EuclideanSpace.norm_sq_eq, hz, one_pow]
  have hreal : (Inner (WithLp.ofLp u) (WithLp.ofLp v)).re =
      (⟪u, v⟫_ℂ).re := by
    simp only [inner_apply, PiLp.inner_apply, RCLike.inner_apply']
  have hinner : 1 - ‖u - v‖ ^ 2 / 2 ≤ (Inner (WithLp.ofLp u) (WithLp.ofLp v)).re := by
    rw [hreal, norm_sub_sq (𝕜 := ℂ), hu, hv,
      show RCLike.re (⟪u, v⟫_ℂ) = (⟪u, v⟫_ℂ).re from rfl]
    linarith
  have htrace := Qatlib.Concepts.MbqcFlow.FlowDecision.pure_traceDistance_le_of_inner
    (WithLp.ofLp u) (WithLp.ofLp v) (normalized u hu) (normalized v hv)
    (‖u - v‖ ^ 2 / 2) hinner
  rw [show 2 * (‖u - v‖ ^ 2 / 2) = ‖u - v‖ ^ 2 by ring,
    Real.sqrt_sq (norm_nonneg _)] at htrace
  unfold traceDistance
  change (outerProduct (WithLp.ofLp u) - outerProduct (WithLp.ofLp v)).traceNorm / 2 ≤ _
  linarith

end Qatlib.Papers.QuantumLWE25.MainResults
