/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Projector overlap and stable amplitude readout

[McArdleGilyenBerta2022], Section 5.4 identifies the intersection through the
unit singular subspace of the product of two orthogonal projections. Appendix B.1
uses the Euclidean postselection amplitude for rank readout. The error bound
uses the induced operator norm on the full space, including any reference system.
It assumes a supplied corner and an amplitude estimate.
-/

set_option autoImplicit false

open scoped InnerProduct InnerProductSpace

namespace Qatlib.Papers.StreamlineTDA22

variable {𝕜 E : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The right singular subspace of (P_K P_I) at singular value one is
(K \cap I). The map in the kernel is ((P_K P_I)^* (P_K P_I) - 1). -/
theorem ker_overlap_gram_sub_id [CompleteSpace E] (K I : Submodule 𝕜 E)
    [K.HasOrthogonalProjection] [I.HasOrthogonalProjection] :
    let M := K.starProjection ∘L I.starProjection
    ((M† ∘L M - ContinuousLinearMap.id 𝕜 E).ker) = K ⊓ I := by
  let M := K.starProjection ∘L I.starProjection
  change (M† ∘L M - ContinuousLinearMap.id 𝕜 E).ker = _
  ext x
  simp only [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    sub_eq_zero]
  constructor
  · intro h
    have hnorm : ‖M x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [M.apply_norm_sq_eq_inner_adjoint_right]
      change RCLike.re (inner 𝕜 x ((M†) (M x))) = _
      rw [h, inner_self_eq_norm_sq]
    have hM : ‖M x‖ = ‖x‖ := by
      simpa only [Real.sqrt_sq (norm_nonneg (M x)), Real.sqrt_sq (norm_nonneg x)] using
        congrArg Real.sqrt hnorm
    have hI : ‖I.starProjection x‖ = ‖x‖ := by
      refine le_antisymm (I.norm_starProjection_apply_le x) ?_
      rw [← hM]
      exact K.norm_starProjection_apply_le (I.starProjection x)
    have hxI := (I.mem_iff_norm_starProjection x).mpr hI
    have hxK : ‖K.starProjection x‖ = ‖x‖ := by
      simpa [M, I.starProjection_eq_self_iff.mpr hxI] using hM
    exact ⟨(K.mem_iff_norm_starProjection x).mpr hxK, hxI⟩
  · rintro ⟨hxK, hxI⟩
    have hK := K.starProjection_eq_self_iff.mpr hxK
    have hI := I.starProjection_eq_self_iff.mpr hxI
    have hMadj : M† = I.starProjection ∘L K.starProjection := by
      rw [show M = K.starProjection ∘L I.starProjection from rfl,
        ContinuousLinearMap.adjoint_comp,
        (isSelfAdjoint_starProjection I).adjoint_eq, (isSelfAdjoint_starProjection K).adjoint_eq]
    change (M†) (M x) = x
    rw [hMadj]
    simp [M, hK, hI]

/-- Theorem 3's deterministic error budget. For unit prepared state, state error and
scaled corner error at most `δ / 4`, and amplitude error at most `δ / (2 * α)`,
the rescaled estimate is within `δ` of the ideal projection amplitude. -/
theorem scaled_amplitude_error_le (P : Submodule 𝕜 E) [P.HasOrthogonalProjection]
    (T : E →L[𝕜] E) (ψ ψapprox : E) (α δ a : ℝ) (hα : 0 < α)
    (hunit : ‖ψapprox‖ = 1) (hstate : ‖ψapprox - ψ‖ ≤ δ / 4)
    (hcorner : ‖(α : 𝕜) • T - P.starProjection‖ ≤ δ / 4)
    (hestimate : |a - ‖T ψapprox‖| ≤ δ / (2 * α)) :
    |α * a - ‖P.starProjection ψ‖| ≤ δ := by
  have hscaled : ‖((α : 𝕜) • T) ψapprox‖ = α * ‖T ψapprox‖ := by
    rw [smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_pos hα]
  have h₁ : |α * a - α * ‖T ψapprox‖| ≤ δ / 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos hα]
    calc
      α * |a - ‖T ψapprox‖| ≤ α * (δ / (2 * α)) :=
        mul_le_mul_of_nonneg_left hestimate hα.le
      _ = δ / 2 := by field_simp
  have h₂ : |α * ‖T ψapprox‖ - ‖P.starProjection ψapprox‖| ≤ δ / 4 := by
    rw [← hscaled]
    calc
      _ ≤ ‖((α : 𝕜) • T - P.starProjection) ψapprox‖ := abs_norm_sub_norm_le _ _
      _ ≤ ‖(α : 𝕜) • T - P.starProjection‖ * ‖ψapprox‖ :=
        ((α : 𝕜) • T - P.starProjection).le_opNorm ψapprox
      _ ≤ δ / 4 := by simpa only [hunit, mul_one] using hcorner
  have h₃ : |‖P.starProjection ψapprox‖ - ‖P.starProjection ψ‖| ≤ δ / 4 := by
    calc
      _ ≤ ‖P.starProjection (ψapprox - ψ)‖ := by
        rw [map_sub]
        exact abs_norm_sub_norm_le _ _
      _ ≤ ‖ψapprox - ψ‖ := P.norm_starProjection_apply_le _
      _ ≤ δ / 4 := hstate
  calc
    _ ≤ |α * a - α * ‖T ψapprox‖| + |α * ‖T ψapprox‖ - ‖P.starProjection ψ‖| :=
      abs_sub_le _ _ _
    _ ≤ |α * a - α * ‖T ψapprox‖| +
        (|α * ‖T ψapprox‖ - ‖P.starProjection ψapprox‖| +
          |‖P.starProjection ψapprox‖ - ‖P.starProjection ψ‖|) := by
      exact add_le_add_right
        (abs_sub_le (α * ‖T ψapprox‖) ‖P.starProjection ψapprox‖ ‖P.starProjection ψ‖) _
    _ ≤ δ := by linarith

end Qatlib.Papers.StreamlineTDA22
