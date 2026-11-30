/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Stability of the inverse-state outputs

The numerical outputs of [UnitarySpace16], Theorem 15 use the Euclidean norm on
state vectors and the induced spectral norm on matrices. For an invertible contraction,
the exact inverse sends unit vectors to vectors of norm at least one. This gives
dimension-independent error bounds for the normalized state, norm, and overlap from
any supplied spectral-norm approximation to the inverse.

See [Fefferman and Lin, arXiv:1604.01384v2](https://arxiv.org/abs/1604.01384v2).
The construction and cost of the inverse approximation are separate.
-/

public section

set_option autoImplicit false

namespace Qatlib.Papers.UnitarySpace16.MainResults

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The inverse of an invertible spectral-norm contraction cannot shorten a Euclidean vector. -/
theorem norm_le_norm_inverse_apply (H : Matrix ι ι ℂ) (hdet : IsUnit H.det)
    (hH : ‖H‖ ≤ 1) (b : EuclideanSpace ℂ ι) :
    ‖b‖ ≤ ‖toEuclideanCLM (n := ι) (𝕜 := ℂ) H⁻¹ b‖ := by
  have hback : toEuclideanCLM (n := ι) (𝕜 := ℂ) H
      (toEuclideanCLM (n := ι) (𝕜 := ℂ) H⁻¹ b) = b := by
    rw [← mul_apply_eq_comp, ← map_mul, H.mul_nonsing_inv hdet, map_one, one_apply_eq_self]
  calc
    ‖b‖ = ‖toEuclideanCLM (n := ι) (𝕜 := ℂ) H
      (toEuclideanCLM (n := ι) (𝕜 := ℂ) H⁻¹ b)‖ := congrArg norm hback.symm
    _ ≤ ‖H‖ * ‖toEuclideanCLM (n := ι) (𝕜 := ℂ) H⁻¹ b‖ :=
      (toEuclideanCLM (n := ι) (𝕜 := ℂ) H).le_opNorm _
    _ ≤ ‖toEuclideanCLM (n := ι) (𝕜 := ℂ) H⁻¹ b‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hH (norm_nonneg _)

/-- A spectral-norm inverse error below one gives a nonzero approximate output on a unit
input. The normalized state has Euclidean error at most twice the inverse error, and the
output norm and any unit test state's absolute overlap have error at most the inverse error. -/
theorem inverse_outputs_stable (H B : Matrix ι ι ℂ) (hdet : IsUnit H.det)
    (hH : ‖H‖ ≤ 1) {ε : ℝ} (hε : ε < 1) (hB : ‖B - H⁻¹‖ ≤ ε)
    (a b : EuclideanSpace ℂ ι) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    let x := toEuclideanCLM (n := ι) (𝕜 := ℂ) H⁻¹ b
    let y := toEuclideanCLM (n := ι) (𝕜 := ℂ) B b
    ‖NormedSpace.normalize y‖ = 1 ∧
      ‖NormedSpace.normalize y - NormedSpace.normalize x‖ ≤ 2 * ε ∧
      |‖y‖ - ‖x‖| ≤ ε ∧ |‖⟪a, y⟫_ℂ‖ - ‖⟪a, x⟫_ℂ‖| ≤ ε := by
  dsimp only
  set x := toEuclideanCLM (n := ι) (𝕜 := ℂ) H⁻¹ b
  set y := toEuclideanCLM (n := ι) (𝕜 := ℂ) B b
  have hx : 1 ≤ ‖x‖ := by
    simpa only [hb] using norm_le_norm_inverse_apply H hdet hH b
  have hxy : ‖y - x‖ ≤ ε := by
    have h := (toEuclideanCLM (n := ι) (𝕜 := ℂ) (B - H⁻¹)).le_opNorm b
    rw [Matrix.l2_opNorm_toEuclideanCLM, hb, mul_one, map_sub, _root_.sub_apply] at h
    exact h.trans hB
  have hnorm := (abs_norm_sub_norm_le y x).trans hxy
  have hy : y ≠ 0 := by
    intro h
    simp [h, norm_neg] at hxy
    linarith
  have hyunit := NormedSpace.norm_normalize hy
  have hscale : ‖x‖ • (NormedSpace.normalize y - NormedSpace.normalize x) =
      (‖x‖ - ‖y‖) • NormedSpace.normalize y + (y - x) := by
    rw [smul_sub, sub_smul, NormedSpace.norm_smul_normalize, NormedSpace.norm_smul_normalize]
    abel
  refine ⟨hyunit, ?_, hnorm, ?_⟩
  · have h := congrArg norm hscale
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)] at h
    calc
      ‖NormedSpace.normalize y - NormedSpace.normalize x‖ ≤
          ‖x‖ * ‖NormedSpace.normalize y - NormedSpace.normalize x‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      _ ≤ 2 * ε := by
        rw [h]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, hyunit, mul_one, abs_sub_comm ‖x‖ ‖y‖]
        linarith
  · refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← inner_sub_right]
    exact (norm_inner_le_norm a (y - x)).trans (by simpa [ha] using hxy)

end Qatlib.Papers.UnitarySpace16.MainResults
