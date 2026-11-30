/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.TopologicalComp.JonesRep.SectorTransfer
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A noncommuting three-strand Jones sector

The example uses the coordinate line and the diagonal line in the complex Euclidean plane.
Their orthogonal projections have sandwich coefficient one half, which corresponds to the
Jones parameter `I`. The example exercises the spectral, irreducibility and phase interfaces.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace QatlibTests.JonesProjectionSector

open Qatlib.Concepts.TopologicalComp.JonesRep
open Complex Matrix WithLp

private abbrev V := EuclideanSpace ℂ (Fin 2)
private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private abbrev E := Module.End ℂ V

private def p : M := !![1, 0; 0, 0]
private def r : M := !![1/2, 1/2; 1/2, 1/2]

private def coordinates : M ≃ₐ[ℂ] E :=
  Matrix.toLinAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis

/-- A matrix acts by multiplication on Euclidean coordinates. -/
private theorem coordinates_apply (A : M) (x : V) (i : Fin 2) :
    coordinates A x i = (A *ᵥ ofLp x) i := by
  have eq : (coordinates A : E) = A.toEuclideanLin :=
    congrArg (fun f : M ≃ₗ[ℂ] E => f A) Matrix.toEuclideanLin_eq_toLin_orthonormal.symm
  rw [eq]
  rfl

/-- Conjugate transpose in these coordinates represents the Hilbert adjoint. -/
private theorem coordinates_star (A : M) :
    star (coordinates A) = coordinates A.conjTranspose := by
  change (Matrix.toLin _ _ A).adjoint = Matrix.toLin _ _ A.conjTranspose
  simpa only [Matrix.toEuclideanLin_eq_toLin_orthonormal] using
    (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm

/-- The coordinate and diagonal lines give a three-strand orthogonal TL system. -/
private def planeProjections : ProjectionSystem 3 V (1/2 : ℂ) where
  proj i := coordinates (![p, r] i)
  idem i := by
    rw [← map_mul]
    apply congrArg coordinates
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      norm_num [p, r, Matrix.mul_apply, Fin.sum_univ_two]
  selfAdjoint i := by
    rw [coordinates_star]
    apply congrArg coordinates
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      norm_num [p, r, Matrix.conjTranspose_apply, star_trivial]
  adjacent i j hij := by
    fin_cases i <;> fin_cases j <;> try (norm_num at hij)
    constructor <;> rw [← map_mul, ← map_mul, ← map_smul] <;>
      apply congrArg coordinates <;>
      ext a b <;> fin_cases a <;> fin_cases b <;>
      norm_num [p, r, Matrix.mul_apply, Fin.sum_univ_two]
  distant i j hij := by omega

/-- The imaginary unit obeys the phase equation for the three-strand example. -/
private theorem phase_I : star I * I = 1 := by
  rw [Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg]

/-- The loop coefficient is two for the phase `I`. -/
private theorem loop_I : (1 + I) ^ 2 = I * 2 := by
  linear_combination Complex.I_mul_I

/-- The two eigenvalue labels are distinct in this example. -/
private theorem I_ne_neg_one : I ≠ -1 := by
  intro h
  have := congrArg Complex.re h
  norm_num at this

private def ρ : BraidGroup 3 →* unitary E :=
  planeProjections.representation phase_I loop_I (by norm_num)

private def e₀ : V := EuclideanSpace.single 0 1
private def e₁ : V := EuclideanSpace.single 1 1

/-- The first projection fixes the first coordinate vector. -/
private theorem p_e₀ : planeProjections.proj 0 e₀ = e₀ := by
  apply PiLp.ext
  intro i
  change coordinates p e₀ i = e₀ i
  rw [coordinates_apply]
  fin_cases i <;> norm_num [e₀, p, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The first projection has range the first coordinate line. -/
private theorem p_range : LinearMap.range (planeProjections.proj 0) = ℂ ∙ e₀ := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨x 0, ?_⟩
    apply PiLp.ext
    intro i
    change (x 0 • e₀) i = coordinates p x i
    rw [coordinates_apply]
    fin_cases i <;> norm_num [e₀, p, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    exact ⟨e₀, p_e₀⟩

/-- Acting by the second projection on the first basis vector yields half their sum. -/
private theorem r_e₀ : planeProjections.proj 1 e₀ = (1/2 : ℂ) • (e₀ + e₁) := by
  apply PiLp.ext
  intro i
  change coordinates r e₀ i = ((1/2 : ℂ) • (e₀ + e₁)) i
  rw [coordinates_apply]
  fin_cases i <;> norm_num [e₀, e₁, r, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The empty word and the second projection produce a spanning cyclic orbit. -/
private theorem plane_cyclic :
    Submodule.span ℂ (Set.range fun w => projectionWord planeProjections w e₀) = ⊤ := by
  let S := Submodule.span ℂ (Set.range fun w => projectionWord planeProjections w e₀)
  have h₀ : e₀ ∈ S := Submodule.subset_span ⟨[], rfl⟩
  have hr : planeProjections.proj 1 e₀ ∈ S := Submodule.subset_span ⟨[1], rfl⟩
  have h₁ : e₁ ∈ S := by
    have := S.sub_mem (S.smul_mem (2 : ℂ) hr) h₀
    simpa [r_e₀, smul_smul, show (2 * (1/2) : ℂ) = 1 by norm_num] using this
  change S = ⊤
  rw [← (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.span_eq]
  apply le_antisymm
  · rw [(EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.span_eq]
    exact le_top
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · simpa [EuclideanSpace.basisFun_apply, e₀] using h₀
    · simpa [EuclideanSpace.basisFun_apply, e₁] using h₁

example : ∀ S : Submodule ℂ V, (∀ (b : BraidGroup 3) (x : V), x ∈ S →
    (ρ b : E) x ∈ S) → S = ⊥ ∨ S = ⊤ :=
  irreducible_of_cyclic_projection planeProjections phase_I loop_I (by norm_num)
    I_ne_neg_one 0 e₀ p_e₀ p_range.le plane_cyclic

example :
    let A : E := ρ (crossing 0)
    A.charpoly.rootMultiplicity (-1) = 1 ∧ A.charpoly.rootMultiplicity I = 1 := by
  have h := crossing_multiplicities planeProjections phase_I loop_I (by norm_num) I_ne_neg_one 0
  have hv : e₀ ≠ 0 := by
    intro hzero
    have := congrArg (fun x : V => x 0) hzero
    norm_num [e₀] at this
  have hr : Module.finrank ℂ (LinearMap.range (planeProjections.proj 0)) = 1 := by
    rw [p_range, finrank_span_singleton (K := ℂ) hv]
  have hn := LinearMap.finrank_range_add_finrank_ker (planeProjections.proj 0)
  rw [hr, finrank_euclideanSpace, Fintype.card_fin] at hn
  have hk : Module.finrank ℂ (LinearMap.ker (planeProjections.proj 0)) = 1 := by omega
  simpa [ρ, hr, hk] using h

example (w : BraidGroup 3) (x : V) : ‖(ρ w : E) x‖ = ‖x‖ :=
  planeProjections.representation_norm phase_I loop_I (by norm_num) w x

example (w : BraidGroup 3) : ‖LinearMap.toContinuousLinearMap (ρ w : E)‖ = 1 :=
  planeProjections.representation_op_norm phase_I loop_I (by norm_num) w

example (w : BraidGroup 3) : (ρ w⁻¹ : E) = star (ρ w : E) :=
  planeProjections.representation_inv phase_I loop_I (by norm_num) w

example (i : Fin 2) : (ρ (crossing i) : E).charpoly = (ρ (crossing 0) : E).charpoly :=
  crossing_charpoly_eq planeProjections phase_I loop_I (by norm_num) i 0

example : planeProjections.proj 0 * planeProjections.proj 1 ≠
    planeProjections.proj 1 * planeProjections.proj 0 := by
  change coordinates p * coordinates r ≠ coordinates r * coordinates p
  rw [← map_mul, ← map_mul]
  intro h
  have h' := congrArg (fun A : M => A 0 1) (coordinates.injective h)
  norm_num [p, r, Matrix.mul_apply, Fin.sum_univ_two] at h'

private def minusPhase : unitary ℂ := ⟨-1, by simp [Unitary.mem_iff]⟩

example (b : BraidGroup 3) :
    (phaseTwist minusPhase ρ b : E) = (phaseCharacter 3 minusPhase b : ℂ) • (ρ b : E) := by
  have h := sector_equivalence_of_generator_match (phaseTwist minusPhase ρ) ρ
    (LinearIsometryEquiv.refl ℂ V) minusPhase (by
      intro i
      rw [phase_twist_crossing, LinearEquiv.conjAlgEquiv_apply]
      simp) b
  simpa [LinearEquiv.conjAlgEquiv_apply] using h

#print axioms Qatlib.Concepts.TopologicalComp.JonesRep.ProjectionSystem.representation
#print axioms Qatlib.Concepts.TopologicalComp.JonesRep.ProjectionSystem.representation_inv
#print axioms Qatlib.Concepts.TopologicalComp.JonesRep.ProjectionSystem.representation_op_norm
#print axioms Qatlib.Concepts.TopologicalComp.JonesRep.crossing_multiplicities
#print axioms Qatlib.Concepts.TopologicalComp.JonesRep.crossing_charpoly_eq
#print axioms Qatlib.Concepts.TopologicalComp.JonesRep.crossing_has_eigenvalue_iff
#print axioms Qatlib.Concepts.TopologicalComp.JonesRep.irreducible_of_cyclic_projection
#print axioms Qatlib.Concepts.TopologicalComp.JonesRep.sector_equivalence_of_generator_match

end QatlibTests.JonesProjectionSector
