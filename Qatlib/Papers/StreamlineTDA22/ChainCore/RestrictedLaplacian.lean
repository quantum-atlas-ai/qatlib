/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Restricted boundaries and persistent Laplacians

The boundary used in [McArdleGilyenBerta2022], Appendix A and Eq. (24),
restricts its domain to later chains whose boundary lies in the early chain space.
Over a real or complex finite-dimensional inner product space, the resulting Laplacian
uses the inherited inner product on this restricted domain. Its nullity is the
dimension of the early cycles minus the dimension of the cycles filled at the later scale.
The input maps are the chain boundaries with their boundary-square-zero relation.
-/

set_option autoImplicit false

open scoped InnerProductSpace
open Module

namespace Qatlib.Papers.StreamlineTDA22

variable {𝕜 E F G : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

/-- The later boundary on the domain of chains whose image is in the early chain space. -/
def restrictedBoundary (B : G →ₗ[𝕜] E) (S : Submodule 𝕜 E) :
    S.comap B →ₗ[𝕜] S :=
  (B.domRestrict (S.comap B)).codRestrict S fun z => z.property

/-- Viewed inside the later chain space, the image of the restricted boundary is
the intersection of the early chain space with the image of the later boundary. -/
theorem range_restrictedBoundary (B : G →ₗ[𝕜] E) (S : Submodule 𝕜 E) :
    (LinearMap.range (restrictedBoundary B S)).map S.subtype = S ⊓ LinearMap.range B := by
  have hcomp : S.subtype ∘ₗ restrictedBoundary B S = B.domRestrict (S.comap B) := by
    ext z
    rfl
  rw [← LinearMap.range_comp, hcomp, LinearMap.range_domRestrict, Submodule.map_comap_eq,
    inf_comm]

/-- If the restricted later boundary lands in early cycles, the persistent Laplacian's
nullity equals the dimension of those cycles minus the dimension of the restricted image.
The term involving the later boundary takes its adjoint on the actual preimage domain. -/
theorem finrank_ker_persistent_laplacian [FiniteDimensional 𝕜 E]
    [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 G]
    (B : G →ₗ[𝕜] E) (S : Submodule 𝕜 E) (A : S →ₗ[𝕜] F)
    (hchain : A ∘ₗ restrictedBoundary B S = 0) :
    finrank 𝕜 (LinearMap.ker ((restrictedBoundary B S) ∘ₗ (restrictedBoundary B S).adjoint +
        A.adjoint ∘ₗ A)) =
      finrank 𝕜 (LinearMap.ker A) - finrank 𝕜 (LinearMap.range (restrictedBoundary B S)) := by
  let D := restrictedBoundary B S
  have hker : LinearMap.ker (D ∘ₗ D.adjoint + A.adjoint ∘ₗ A) =
      (LinearMap.range D)ᗮ ⊓ LinearMap.ker A := by
    rw [D.orthogonal_range]
    ext x
    simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.comp_apply]
    constructor
    · intro h
      have henergy := congrArg (fun y : S => RCLike.re (inner 𝕜 y x)) h
      simp only [inner_add_left, map_add, inner_zero_left, map_zero] at henergy
      rw [← D.adjoint_inner_right (D.adjoint x) x, A.adjoint_inner_left,
        inner_self_eq_norm_sq, inner_self_eq_norm_sq] at henergy
      have hD : ‖D.adjoint x‖ ^ 2 = 0 :=
        le_antisymm (by linarith [sq_nonneg ‖A x‖]) (sq_nonneg _)
      have hA : ‖A x‖ ^ 2 = 0 :=
        le_antisymm (by linarith [sq_nonneg ‖D.adjoint x‖]) (sq_nonneg _)
      exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hD), norm_eq_zero.mp (sq_eq_zero_iff.mp hA)⟩
    · rintro ⟨hD, hA⟩
      simp [hD, hA]
  change finrank 𝕜 (LinearMap.ker (D ∘ₗ D.adjoint + A.adjoint ∘ₗ A)) = _
  rw [hker]
  have hle : LinearMap.range D ≤ LinearMap.ker A := by
    rintro _ ⟨z, rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.congr_fun hchain z)
  have hdim := Submodule.finrank_add_inf_finrank_orthogonal hle
  change _ = finrank 𝕜 (LinearMap.ker A) - finrank 𝕜 (LinearMap.range D)
  omega

/-- Subtracting the filled-cycle projector from the cycle projector gives the
orthogonal projector onto persistent harmonic classes. Its range has dimension
`dim K - dim Fills` for the nested subspaces of filled cycles and all cycles. -/
theorem persistent_projector_and_rank [FiniteDimensional 𝕜 E]
    (K Fills : Submodule 𝕜 E) (hFK : Fills ≤ K) :
    K.starProjection - Fills.starProjection = (Fillsᗮ ⊓ K).starProjection ∧
      finrank 𝕜 (K.starProjection - Fills.starProjection).range =
        finrank 𝕜 K - finrank 𝕜 Fills := by
  have hproj : K.starProjection - Fills.starProjection = (Fillsᗮ ⊓ K).starProjection := by
    ext x
    change K.starProjection x - Fills.starProjection x = (Fillsᗮ ⊓ K).starProjection x
    have hcomp : Fills.starProjection (K.starProjection x) = Fills.starProjection x :=
      congrArg (fun T : E →L[𝕜] E => T x)
        (Submodule.starProjection_comp_starProjection_of_le hFK)
    apply Eq.symm
    apply (Fillsᗮ ⊓ K).eq_starProjection_of_mem_orthogonal
    · rw [Submodule.mem_inf]
      exact ⟨by rw [← hcomp]; exact Fills.sub_starProjection_mem_orthogonal _,
        K.sub_mem (K.starProjection_apply_mem _) (hFK (Fills.starProjection_apply_mem _))⟩
    · have heq : x - (K.starProjection x - Fills.starProjection x) =
          (x - K.starProjection x) + Fills.starProjection x := by abel
      rw [heq]
      exact (Fillsᗮ ⊓ K)ᗮ.add_mem
        (Submodule.orthogonal_le (inf_le_right : Fillsᗮ ⊓ K ≤ K)
          (K.sub_starProjection_mem_orthogonal x))
        (Submodule.orthogonal_le (inf_le_left : Fillsᗮ ⊓ K ≤ Fillsᗮ)
          (Fills.le_orthogonal_orthogonal (Fills.starProjection_apply_mem _)))
  refine ⟨hproj, ?_⟩
  rw [hproj, Submodule.range_starProjection]
  have := Submodule.finrank_add_inf_finrank_orthogonal hFK
  omega

end Qatlib.Papers.StreamlineTDA22
