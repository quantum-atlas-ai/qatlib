/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.BayesianPDEAn26.LossBounds.StatisticalError
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Projected solver output and Hadamard interference

[AnLiTangXiong2026], §§2–3, Eqs. (3.3)–(3.6), compares the complete solver and
observation preparations. On the |1⟩ branch the controlled operation applies the
solver and unprepares the observation. Interference with the |0⟩ branch supplies
the real overlap. A separate projection-success experiment supplies the mass of
the useful output; the component orthogonal to the observation does not contribute.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.BayesianPDEAn26.LossBounds

open Qatlib.Papers.BayesianPDEAn26.LossBounds (estLoss)
open scoped ComplexInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The control Hadamard on the two amplitude branches. -/
def controlHadamard (z : E × E) : E × E :=
  ((Real.sqrt 2)⁻¹ • (z.1 + z.2), (Real.sqrt 2)⁻¹ • (z.1 - z.2))

/-- Execute H, controlled O_obs† U_solver, and H on a control in |0⟩ and the
common initial vector z. Only the control-one branch applies the solver. -/
def testBranches (prep solve obs : E ≃ₗᵢ[ℂ] E) (z : E) : E × E :=
  let branches := controlHadamard (z, 0)
  controlHadamard (branches.1, obs.symm (solve (prep branches.2)))

/-- The actual control-zero amplitude is one half of z plus the relative prepared state. -/
theorem zero_control_amplitude (prep solve obs : E ≃ₗᵢ[ℂ] E) (z : E) :
    (testBranches prep solve obs z).1 = (1/2 : ℝ) • (z + obs.symm (solve (prep z))) := by
  have hc : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1/2 : ℝ) := by
    rw [←mul_inv,←sq,Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [testBranches,controlHadamard,add_zero,sub_zero]
  let a := (Real.sqrt 2)⁻¹
  have hm (U : E ≃ₗᵢ[ℂ] E) (w : E) : U (a • w) = a • U w := by
    change U.toLinearEquiv (a • w) = a • U.toLinearEquiv w
    exact U.toLinearEquiv.map_smul_of_tower a w
  change a • (a • z + obs.symm (solve (prep (a • z)))) = _
  rw [hm,hm,hm,←smul_add,smul_smul,hc]

/-- The control-zero Born probability of the executed test is (1+Re⟨obs,solver⟩)/2. -/
theorem hadamard_probability (prep solve obs : E ≃ₗᵢ[ℂ] E) (z : E) (hz : ‖z‖=1) :
    ‖(testBranches prep solve obs z).1‖^2 = (1+(⟪obs z, solve (prep z)⟫).re)/2 := by
  rw [zero_control_amplitude,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num),mul_pow,
    norm_add_sq (𝕜 := ℂ),hz,obs.symm.norm_map,solve.norm_map,prep.norm_map,hz]
  have h := obs.inner_map_map z (obs.symm (solve (prep z)))
  rw [obs.apply_symm_apply] at h
  change (1 / 2 : ℝ)^2 * (1^2 + 2 * (⟪z,obs.symm (solve (prep z))⟫).re + 1^2) = _
  rw [←h]
  ring

/-- The success event projects onto the designated sector, so its Born
weight equals the squared norm of the projected solver state. -/
theorem projection_probability (K : Submodule ℂ E) [K.HasOrthogonalProjection] (v : E) :
    (⟪v, K.starProjection v⟫).re = ‖K.starProjection v‖ ^ 2 := by
  have hs := K.inner_starProjection_left_eq_right v (K.starProjection v)
  have he : K.starProjection (K.starProjection v) = K.starProjection v :=
    K.starProjection_eq_self_iff.mpr (by simp)
  rw [he] at hs
  rw [← hs]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

/-- Only the projected solver output contributes to interference with an
observation supported on the successful sector. -/
theorem projected_overlap (prep solve obs : E ≃ₗᵢ[ℂ] E) (z : E) (hz : ‖z‖ = 1)
    (K : Submodule ℂ E) [K.HasOrthogonalProjection] (hobs : obs z ∈ K) :
    let pH := ‖(testBranches prep solve obs z).1‖ ^ 2
    2 * pH - 1 = (⟪obs z, K.starProjection (solve (prep z))⟫).re := by
  dsimp only
  rw [hadamard_probability _ _ _ _ hz, ← K.inner_starProjection_left_eq_right,
    K.starProjection_eq_self_iff.mpr hobs]
  ring

/-- The physical loss reconstructed from the two Born weights is the squared
distance of the two scaled states, including when the projection has zero mass. -/
theorem physical_loss_readout (prep solve obs : E ≃ₗᵢ[ℂ] E) (z : E) (hz : ‖z‖ = 1)
    (K : Submodule ℂ E) [K.HasOrthogonalProjection] (hobs : obs z ∈ K)
    (solverScale obsScale : ℝ) :
    let v := solve (prep z)
    let pH := ‖(testBranches prep solve obs z).1‖ ^ 2
    let pS := (⟪v, K.starProjection v⟫).re
    ‖obsScale • obs z - solverScale • K.starProjection v‖ ^ 2 =
      obsScale ^ 2 + solverScale ^ 2 * pS - 2 * obsScale * solverScale * (2 * pH - 1) := by
  dsimp only
  rw [projection_probability, projected_overlap _ _ _ _ hz K hobs,
    norm_sub_sq (𝕜 := ℂ), norm_smul, norm_smul]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left,
    inner_smul_real_right, smul_eq_mul, mul_assoc, RCLike.re_ofReal_mul, Real.norm_eq_abs,
    mul_pow, sq_abs, obs.norm_map, hz, mul_one]
  have re_complex (w : ℂ) : RCLike.re w = w.re := rfl
  simp only [re_complex]
  ring

/-- The normalized loss uses the same Born weights after dividing by the
positive norm of the projected solver state. -/
theorem normalized_loss_readout (prep solve obs : E ≃ₗᵢ[ℂ] E) (z : E) (hz : ‖z‖ = 1)
    (K : Submodule ℂ E) [K.HasOrthogonalProjection] (hobs : obs z ∈ K)
    (hpos : 0 < ‖K.starProjection (solve (prep z))‖) :
    let v := solve (prep z)
    let pH := ‖(testBranches prep solve obs z).1‖ ^ 2
    let pS := (⟪v, K.starProjection v⟫).re
    |2 * pH - 1| ≤ Real.sqrt pS ∧
    estLoss pH pS = ‖obs z - ‖K.starProjection v‖⁻¹ • K.starProjection v‖ ^ 2 := by
  dsimp only
  rw [projection_probability, Real.sqrt_sq (norm_nonneg _)]
  let w := K.starProjection (solve (prep z))
  have ho : ‖obs z‖ = 1 := (obs.norm_map z).trans hz
  have hprob : 2 * ‖(testBranches prep solve obs z).1‖ ^ 2 - 1 = (⟪obs z, w⟫).re :=
    projected_overlap _ _ _ _ hz K hobs
  constructor
  · rw [hprob]
    apply (Complex.abs_re_le_norm _).trans
    simpa [ho] using norm_inner_le_norm (obs z) w
  change estLoss _ (‖w‖ ^ 2) = ‖obs z - ‖w‖⁻¹ • w‖ ^ 2
  have hscale : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hpos.ne']
  rw [estLoss, Real.sqrt_sq (norm_nonneg _), norm_sub_sq (𝕜 := ℂ), ho, hscale]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_right,
    smul_eq_mul, RCLike.re_ofReal_mul]
  change 2 - _ / _ = 1 ^ 2 - 2 * (‖w‖⁻¹ * (⟪obs z, w⟫).re) + 1 ^ 2
  rw [← hprob]
  ring

end Qatlib.Papers.BayesianPDEAn26.LossBounds
