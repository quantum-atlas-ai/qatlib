module

import Qatlib.Papers.StreamlineTDA22.ChainCore.RestrictedLaplacian
import Qatlib.Papers.StreamlineTDA22.MainResults.ClippedBettiEstimate
import Qatlib.Papers.StreamlineTDA22.ProjectorWord.OverlapReadout
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Persistent boundaries and rank-readout regression

The early plane retains two axes of a Euclidean three-space. The later boundary
hits one early axis and one exterior axis, so the true domain excludes the
exterior direction and the early Laplacian has a surviving harmonic direction.
The readout examples exercise a nonzero projection and perturbed scalar estimates.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped InnerProduct InnerProductSpace

namespace QatlibTests.StreamlineTDAPersistentReadout

open Qatlib.Papers.StreamlineTDA22

private abbrev Space := EuclideanSpace ℝ (Fin 3)

private noncomputable def axis (i : Fin 3) : Space := PiLp.single 2 i 1

private noncomputable def early : Submodule ℝ Space :=
  LinearMap.ker (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 2)

private noncomputable def line : Submodule ℝ Space := ℝ ∙ axis 0

private noncomputable def tilted : Submodule ℝ Space :=
  Submodule.span ℝ {axis 0, axis 1 + axis 2}

private noncomputable def laterBoundary : Space →ₗ[ℝ] Space :=
  (LinearMap.toSpanSingleton ℝ Space (axis 0)).comp
    (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 0) +
  (LinearMap.toSpanSingleton ℝ Space (axis 2)).comp
    (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 2)

/-- The first basis vector lies in the early plane. -/
private theorem axis_zero_mem_early : axis 0 ∈ early := by
  norm_num [early, axis, LinearMap.mem_ker, PiLp.projₗ, PiLp.single_apply]

/-- The first axis spans a line in the early plane. -/
private theorem line_le_early : line ≤ early :=
  Submodule.span_le.mpr (Set.singleton_subset_iff.mpr axis_zero_mem_early)

example : axis 0 ∈ (LinearMap.range (restrictedBoundary laterBoundary early)).map early.subtype := by
  rw [range_restrictedBoundary]
  exact ⟨axis_zero_mem_early, ⟨axis 0, by
    norm_num [laterBoundary, axis, PiLp.projₗ, PiLp.single_apply]⟩⟩

example : axis 2 ∉ early.comap laterBoundary := by
  change laterBoundary (axis 2) ∉ early
  norm_num [laterBoundary, early, axis, LinearMap.mem_ker, PiLp.projₗ, PiLp.single_apply]

example :
    let D := restrictedBoundary laterBoundary early
    let A : early →ₗ[ℝ] ℝ := 0
    Module.finrank ℝ (LinearMap.ker (D ∘ₗ D.adjoint + A.adjoint ∘ₗ A)) =
      Module.finrank ℝ (LinearMap.ker A) - Module.finrank ℝ (LinearMap.range D) :=
  finrank_ker_persistent_laplacian laterBoundary early (0 : early →ₗ[ℝ] ℝ) (by simp)

example :
    (early.starProjection - line.starProjection) (axis 1) =
      (lineᗮ ⊓ early).starProjection (axis 1) :=
  congrArg (fun T : Space →L[ℝ] Space => T (axis 1))
    (persistent_projector_and_rank early line line_le_early).1

noncomputable example :
    let M := early.starProjection ∘L tilted.starProjection
    axis 0 ∈ (M† ∘L M - ContinuousLinearMap.id ℝ Space).ker := by
  dsimp only
  rw [ker_overlap_gram_sub_id early tilted]
  exact ⟨axis_zero_mem_early, Submodule.subset_span (Set.mem_insert _ _)⟩

example : |2 * (12 / 25 : ℝ) - 1| ≤ 1 / 5 := by
  let T := (49 / 100 : ℝ) • line.starProjection
  have hfix : line.starProjection (axis 0) = axis 0 :=
    line.starProjection_eq_self_iff.mpr (Submodule.subset_span (Set.mem_singleton _))
  have hunit : ‖axis 0‖ = 1 := by simp [axis]
  have hcorner : ‖(2 : ℝ) • T - line.starProjection‖ ≤ (1 / 5 : ℝ) / 4 := by
    have heq : (2 : ℝ) • T - line.starProjection = (-1 / 50 : ℝ) • line.starProjection := calc
      _ = ((2 : ℝ) * (49 / 100)) • line.starProjection - (1 : ℝ) • line.starProjection := by
        simp [T, smul_smul]
      _ = _ := by rw [← sub_smul]; norm_num
    rw [heq, norm_smul]
    norm_num
    linarith [line.starProjection_norm_le]
  have hestimate : |(12 / 25 : ℝ) - ‖T (axis 0)‖| ≤ (1 / 5 : ℝ) / (2 * 2) := by
    norm_num [T, hfix, norm_smul, hunit]
  simpa only [hfix, hunit] using
    scaled_amplitude_error_le line T (axis 0) (axis 0) 2 (1 / 5) (12 / 25)
      (by norm_num) hunit (by norm_num) hcorner hestimate

example : |16 * clipAmplitude (65 / 128) ^ 2 * clipAmplitude (31 / 64) ^ 2 - 1| ≤ 1 / 2 := by
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have hsqrt16 : Real.sqrt (16 : ℝ) = 4 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  apply clipped_betti_error_le 16 4 1 4 (1 / 2) <;> try norm_num
  all_goals norm_num [hsqrt4, hsqrt16]

end QatlibTests.StreamlineTDAPersistentReadout
