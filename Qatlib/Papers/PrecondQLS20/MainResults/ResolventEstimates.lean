/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.PrecondQLS20.MainResults.Lemma11.SourceLemma11
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm

/-!
# Resolvent estimates for preconditioned matrix functions

[TongAnWiebeLin2021], Theorem 17 and Lemma 22 of [arXiv v2](https://arxiv.org/abs/2008.13295v2).
The Green's-function estimate combines a trace-norm state error with a scalar shift of the
resolvent. For a contour family the spectral estimates in Eq. (42) give a common bound on
the inverse-preconditioner norms in Eq. (43). Both results take the relevant resolvent norm
bounds as inputs. Contour construction, sampling and oracle costs are outside their scope.
-/

public section

namespace Qatlib.Papers.PrecondQLS20

open Matrix
open scoped Matrix.Norms.L2Operator

/-- In the Green's-function observable, a real energy shift of size at most `s` and trace
distance at most `ς` contribute at most `8ς/(3σ) + s/η²`. The left and right insertions are
contractions, and the two resolvents obey the broadening bound `1/η`. -/
theorem greens_function_error_le {I : Type*} [Fintype I] [DecidableEq I]
    (M L R ρ τ : Matrix I I ℂ) {e η σ ς s : ℝ}
    (hη : 0 < η) (hM : IsUnit M.det) (hN : IsUnit (M + e • (1 : Matrix I I ℂ)).det)
    (hr : ‖M⁻¹‖ ≤ η⁻¹) (hr' : ‖(M + e • (1 : Matrix I I ℂ))⁻¹‖ ≤ η⁻¹)
    (hscale : ‖M⁻¹‖ ≤ 4 / (3 * σ)) (hL : ‖L‖ ≤ 1) (hR : ‖R‖ ≤ 1)
    (hτ : Matrix.traceNorm τ = 1) (hρτ : Matrix.traceNorm (ρ - τ) ≤ 2 * ς)
    (he : |e| ≤ s) :
    ‖Matrix.trace (L * M⁻¹ * R * ρ) -
        Matrix.trace (L * (M + e • (1 : Matrix I I ℂ))⁻¹ * R * τ)‖
      ≤ 8 * ς / (3 * σ) + s / η ^ 2 := by
  let N := M + e • (1 : Matrix I I ℂ)
  change ‖Matrix.trace (L * M⁻¹ * R * ρ) - Matrix.trace (L * N⁻¹ * R * τ)‖ ≤ _
  have hdiff : M⁻¹ - N⁻¹ = e • (M⁻¹ * N⁻¹) := by
    calc
      _ = M⁻¹ * (N - M) * N⁻¹ := by
        rw [mul_sub, sub_mul, Matrix.mul_assoc M⁻¹ N, mul_nonsing_inv _ hN,
          nonsing_inv_mul _ hM, mul_one, one_mul]
      _ = _ := by simp [N]
  have hshift : ‖M⁻¹ - N⁻¹‖ ≤ s / η ^ 2 := by
    rw [hdiff, norm_smul, Real.norm_eq_abs]
    have hprod : ‖M⁻¹ * N⁻¹‖ ≤ η⁻¹ * η⁻¹ :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hr hr' (norm_nonneg _) (inv_nonneg.mpr hη.le))
    calc
      _ ≤ s * (η⁻¹ * η⁻¹) :=
        mul_le_mul he hprod (norm_nonneg _) (abs_nonneg e |>.trans he)
      _ = _ := by rw [pow_two, div_eq_mul_inv, _root_.mul_inv_rev]
  have hsandwich (T : Matrix I I ℂ) : ‖L * T * R‖ ≤ ‖T‖ := by
    calc
      _ ≤ ‖L * T‖ * ‖R‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖L * T‖ := mul_le_of_le_one_right (norm_nonneg _) hR
      _ ≤ ‖L‖ * ‖T‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖T‖ := mul_le_of_le_one_left (norm_nonneg _) hL
  have htrace (X Y : Matrix I I ℂ) : ‖Matrix.trace (X * Y)‖ ≤ ‖X‖ * Matrix.traceNorm Y :=
    (Matrix.abs_trace_le_traceNorm _).trans (Matrix.traceNorm_mul_le_opNorm_traceNorm _ _)
  have hsum : Matrix.trace (L * M⁻¹ * R * ρ) - Matrix.trace (L * N⁻¹ * R * τ) =
      Matrix.trace (L * M⁻¹ * R * (ρ - τ)) + Matrix.trace (L * (M⁻¹ - N⁻¹) * R * τ) := by
    simp only [mul_sub, sub_mul, Matrix.trace_sub]
    abel
  rw [hsum]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc
      _ ≤ ‖L * M⁻¹ * R‖ * Matrix.traceNorm (ρ - τ) := htrace _ _
      _ ≤ (4 / (3 * σ)) * (2 * ς) :=
        mul_le_mul ((hsandwich _).trans hscale) hρτ (Matrix.traceNorm_nonneg _)
          ((norm_nonneg _).trans hscale)
      _ = _ := by ring
  · calc
      _ ≤ ‖L * (M⁻¹ - N⁻¹) * R‖ * Matrix.traceNorm τ := htrace _ _
      _ ≤ _ := by rw [hτ, mul_one]; exact (hsandwich _).trans hshift

/-- For `β, α ≥ 1`, the contour bounds in Eq. (42) imply that `1/(13βα)` is a common
inverse-norm gap in Eq. (43). The constant is independent of the contour index and dimension. -/
theorem contour_preconditioner_inverse_norm_le
    {J I : Type*} [Fintype I] [DecidableEq I]
    (A B : J → Matrix I I ℂ) {β α : ℝ} (hβ : 1 ≤ β) (hα : 1 ≤ α)
    (hA : ∀ j, IsUnit (A j).det) (hAB : ∀ j, IsUnit (A j + B j).det)
    (hres : ∀ j, ‖(A j + B j)⁻¹‖ ≤ 2 * max β 3)
    (hpert : ∀ j, ‖B j‖ ≤ 1 + α) :
    ∀ j, ‖(1 + (A j)⁻¹ * B j)⁻¹‖ ≤ 13 * β * α := by
  intro j
  have hfactor : 1 + (A j)⁻¹ * B j = (A j)⁻¹ * (A j + B j) := by
    rw [mul_add, nonsing_inv_mul _ (hA j)]
  have hid : (1 + (A j)⁻¹ * B j)⁻¹ = 1 - (A j + B j)⁻¹ * B j := by
    rw [hfactor, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ (hA j)]
    have h := nonsing_inv_mul (A j + B j) (hAB j)
    rw [mul_add] at h
    rw [← h, add_sub_cancel_right]
  rw [hid]
  have hb : 2 * max β 3 ≤ 6 * β := by
    rw [mul_comm 2, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact max_le (by linarith) (by linarith)
  calc
    _ ≤ ‖(1 : Matrix I I ℂ)‖ + ‖(A j + B j)⁻¹ * B j‖ := norm_sub_le _ _
    _ ≤ 1 + (6 * β) * (2 * α) :=
      add_le_add Qatlib.Concepts.BlockEncoding.Encoding.matrix_one_norm_le
        ((Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul ((hres j).trans hb) ((hpert j).trans (by linarith))
          (norm_nonneg _) (by positivity)))
    _ ≤ _ := by
      have hβα : 1 ≤ β * α := by nlinarith [mul_nonneg (sub_nonneg.mpr hβ) (sub_nonneg.mpr hα)]
      nlinarith

end Qatlib.Papers.PrecondQLS20
