/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumLWE25.MainResults.SourceModel
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Conditional Gaussian amplitudes in the LWE-to-EDCP reduction

The proof of [ChenHuLiuLuoTu2025], Theorem 45, completes a square in the amplitude
after fixing the measured residue and its short representative. We prove the exact
factorization with the Euclidean norm, keeping the scalar prefactor independent of
the first-register label. We also prove the Euclidean tail-containment step of
Lemma 50. The lattice counting, Gaussian mass estimates and success probability
of the quantum procedure are outside these results.

[arXiv:2310.00644v2](https://arxiv.org/abs/2310.00644v2)
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QuantumLWE25.MainResults

open Qatlib.Papers.QuantumLWE25.MainResults (gaussianWeight)
open scoped InnerProductSpace

/-- The conditional EDCP amplitude is a shifted Gaussian times a positive scalar
independent of the label. Here `b = βq` is the width of the multivariate Gaussian. -/
theorem edcp_gaussian_amplitude_factorization {m : ℕ}
    (x e : EuclideanSpace ℝ (Fin m)) {α b : ℝ} (hα : 0 < α) (hb : 0 < b) :
    let d := α ^ 2 * ‖e‖ ^ 2 + b ^ 2
    let σ := α * b / Real.sqrt d
    let c := -(α ^ 2 * ⟪x, e⟫_ℝ) / d
    let residual := ‖x‖ ^ 2 / b ^ 2 - c ^ 2 / σ ^ 2
    0 < σ ∧ ∀ j : ℝ, gaussianWeight α j * gaussianWeight b ‖x + j • e‖ =
      Real.exp (-(Real.pi * residual)) * gaussianWeight σ (j - c) := by
  dsimp
  set d := α ^ 2 * ‖e‖ ^ 2 + b ^ 2 with hd
  have hd_pos : 0 < d := by positivity
  have hsqrt : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_pos.le
  refine ⟨by positivity, fun j => ?_⟩
  rw [gaussianWeight, gaussianWeight, gaussianWeight, ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs]
  simp only [div_pow, mul_pow, sq_abs, hsqrt]
  field_simp [hα.ne', hb.ne', hd_pos.ne']
  rw [hd]
  ring

/-- In the short-label part of the truncation argument, every discarded vector remains
in the Gaussian tail after translation by the label times the error vector. The
cutoff is at least the tail radius plus the maximum translation length. -/
theorem edcp_shifted_norm_ge_tail_radius {m : ℕ} (x e : EuclideanSpace ℝ (Fin m))
    {j J E R L : ℝ} (hj : |j| ≤ J) (hE : 0 ≤ E) (he : ‖e‖ ≤ E)
    (hcut : R + J * E ≤ L) (hx : L ≤ ‖x‖) :
    R ≤ ‖x + j • e‖ := by
  have hshift : ‖j • e‖ ≤ J * E := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |j| * ‖e‖ ≤ |j| * E := mul_le_mul_of_nonneg_left he (abs_nonneg j)
      _ ≤ J * E := mul_le_mul_of_nonneg_right hj hE
  have htriangle := norm_sub_le (x + j • e) (j • e)
  rw [add_sub_cancel_right] at htriangle
  linarith

end Qatlib.Papers.QuantumLWE25.MainResults
