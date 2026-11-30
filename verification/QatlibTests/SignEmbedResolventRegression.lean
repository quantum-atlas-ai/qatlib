/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SignEmbed26.SignCore.SylvesterResolvent
import Qatlib.Papers.SignEmbed26.SignCore.FieldOfValuesResolvent
import Qatlib.Papers.SignEmbed26.MatrixSqrt.SquareRootResolvent

/-!
# Sign-embedding resolvent regressions

The tests use dimension two, a nonzero triangular coupling, and nonzero real parameters
for both the imaginary and positive shifts.
-/

open Matrix Qatlib.Papers.SignEmbed26.SignCore Qatlib.Papers.SignEmbed26.MatrixSqrt
open Qatlib.Papers.SignEmbed26.SignCore Qatlib.Papers.SignEmbed26.MatrixSqrt
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-- A strictly accretive contraction with eigenvalue one half. -/
private noncomputable def halfIdentity : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • 1

/-- The upper-right entry of the Sylvester coupling is nonzero. -/
private def coupling : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

/-- A nonzero complex multiple of the identity is invertible. -/
private theorem isUnit_scalar_identity {z : ℂ} (hz : z ≠ 0) :
    IsUnit (z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨z⁻¹ • 1, ?_⟩
  simp [smul_smul, hz]

/-- The numerical range of the half-scaled identity has real part one half. -/
private theorem half_identity_gap : FieldOfValuesGap halfIdentity (1 / 2) := by
  intro x
  have hx : toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) halfIdentity x = (1 / 2 : ℂ) • x := by
    simp [halfIdentity]
  rw [hx, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [Complex.mul_re, ← Complex.ofReal_pow]

/-- The half-scaled identity is a spectral contraction. -/
private theorem half_identity_norm : ‖halfIdentity‖ ≤ 1 := by
  have hn : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 := by
    rw [← l2_opNorm_toEuclideanCLM, map_one]
    exact ContinuousLinearMap.norm_id_le
  rw [halfIdentity, norm_smul, norm_div]
  norm_num

/-- The shift by one gives an invertible positive-shift matrix. -/
private theorem unit_positive_shift :
    IsUnit (halfIdentity + ((1 : ℂ) ^ 2) • 1) := by
  rw [halfIdentity, ← add_smul]
  apply isUnit_scalar_identity
  norm_num

example : toBlocks₁₂ ((2 : ℂ) • 1 - augmented halfIdentity coupling halfIdentity)⁻¹ =
    ((2 : ℂ) • 1 - halfIdentity)⁻¹ * coupling * ((2 : ℂ) • 1 + halfIdentity)⁻¹ := by
  apply sylvester_resolvent_block
  · rw [halfIdentity, ← sub_smul]
    exact isUnit_scalar_identity (by norm_num)
  · rw [halfIdentity, ← add_smul]
    exact isUnit_scalar_identity (by norm_num)

example : IsUnit (sqrtAugmented halfIdentity - Complex.I • 1) := by
  simpa using (sqrt_embedding_resolvent halfIdentity 1 (by simpa using unit_positive_shift)).1

example : Complex.I ∉ spectrum ℂ (sqrtAugmented halfIdentity) := by
  have h := sqrt_embedding_imaginary_axis_excluded halfIdentity (fun x hx => by
    rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one, halfIdentity, ← sub_smul]
    apply isUnit_scalar_identity
    intro he
    have hr := congrArg Complex.re (sub_eq_zero.mp he)
    norm_num [Complex.div_re] at hr
    linarith) 1
  simpa using h

example :
    toBlocks₂₁ ((sqrtAugmented halfIdentity - Complex.I • 1)⁻¹ +
      (sqrtAugmented halfIdentity + Complex.I • 1)⁻¹) =
        (2 : ℂ) • (halfIdentity + 1)⁻¹ := by
  simpa using
    (sqrt_embedding_symmetrized_blocks halfIdentity 1 (by simpa using unit_positive_shift)).1

example : ‖(halfIdentity + (2 * Complex.I) • 1)⁻¹‖ ≤ 2 := by
  simpa using (imaginary_shift_resolvent_bound halfIdentity (by norm_num) half_identity_gap 2).2.1

example : ‖(halfIdentity + (2 * Complex.I) • 1)⁻¹‖ ≤ (2 - ‖halfIdentity‖)⁻¹ := by
  have ht : ‖halfIdentity‖ < |(2 : ℝ)| := by
    rw [abs_of_pos (by norm_num)]
    linarith [half_identity_norm]
  simpa using (imaginary_shift_resolvent_bound halfIdentity (by norm_num) half_identity_gap 2).2.2 ht

example : 2 * ‖(halfIdentity + 1)⁻¹‖ ≤ 4 / 3 := by
  have h := (positive_shift_profile_bound halfIdentity (by norm_num) (by norm_num)
    half_identity_gap half_identity_norm 1).2.2.1
  norm_num at h ⊢
  exact h

#print axioms sylvester_resolvent_block
#print axioms sqrt_embedding_resolvent
#print axioms sqrt_embedding_imaginary_axis_excluded
#print axioms sqrt_embedding_symmetrized_blocks
#print axioms imaginary_shift_resolvent_bound
#print axioms positive_shift_profile_bound
