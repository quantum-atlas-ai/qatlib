/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.Compression
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# The least physical generalized root of QLanczos

The least value is attained by a nonzero physical state. Identifying
it with the existing subspace infimum makes the variational bound on
the final state applicable to the actual generalized eigenproblem in
arXiv:1901.07653v3, pp. 5 and 12.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.Minimum

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate ComplexOrder
open Module.End
open Pencil

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Matrix ι ι ℂ} {v : κ → State ι}
open Compression

variable {S : Submodule ℂ (State ι)} {E : ℝ}

/-- The existing subspace infimum is the infimum for the compressed operator. -/
theorem infimum_eq (H : Matrix ι ι ℂ) (S : Submodule ℂ (State ι)) :
    (⨅ x : {x : S // x ≠ 0}, RCLike.re ⟪compress H S x,x.val⟫_ℂ / ‖x.val‖^2) =
      subspaceGroundEnergy (hamCLM H) S := by
  let f : {x : S // x ≠ 0} ≃ {x : State ι // x ∈ S ∧ x ≠ 0} :=
    { toFun := fun x => ⟨x.val,x.val.property,Submodule.coe_eq_zero.not.mpr x.property⟩
      invFun := fun x => ⟨⟨x.val,x.property.1⟩,Submodule.coe_eq_zero.not.mp x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let g : {x : State ι // x ∈ S ∧ x ≠ 0} → ℝ :=
    fun x => (hamCLM H).rayleighQuotient x
  refine Eq.trans ?_ (Equiv.iInf_comp (g := g) f)
  exact iInf_congr fun x => rayleigh H x.val

/-- Nontrivial finite-dimensional trial spaces attain the lower endpoint. -/
theorem minimum_eigenvalue (hH : H.IsHermitian) {y : State ι} (hy : y ∈ S) (hn : y ≠ 0) :
    (compress H S).HasEigenvalue (subspaceGroundEnergy (hamCLM H) S : ℂ) := by
  let : Nontrivial S := ⟨⟨⟨y,hy⟩,0,fun h => hn (congrArg Subtype.val h)⟩⟩
  rw [← infimum_eq]
  exact (symmetric hH S).hasEigenvalue_iInf_of_finiteDimensional

/-- A nonzero eigenvector of the compression has the corresponding
physical Rayleigh quotient, without rescaling its coefficients. -/
theorem eigen_energy {x : S} (hx : x ≠ 0) (he : compress H S x = (E : ℂ) • x) :
    (hamCLM H).rayleighQuotient x = E := by
  rw [← rayleigh H x, he]
  have hm : ⟪(E:ℂ) • x,x⟫_ℂ = ((E*‖x‖^2 : ℝ) : ℂ) := by
    change ⟪(E:ℂ) • (x : State ι),(x : State ι)⟫_ℂ = _
    rw [inner_smul_left,Complex.conj_ofReal,inner_self_eq_norm_sq_to_K,
      Complex.ofReal_mul,Complex.ofReal_pow]
    rfl
  rw [hm]
  change E * ‖x‖^2 / ‖x‖^2 = E
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))

variable [Fintype κ]

/-- Any admissible solution to Hx = E Sx carries the physical energy E. -/
theorem root_energy {x : κ → ℂ} (hx : gram ℂ v *ᵥ x ≠ 0)
    (he : energyMatrix H v *ᵥ x = (E : ℂ) • (gram ℂ v *ᵥ x)) :
    (hamCLM H).rayleighQuotient (synthesize v x) = E :=
  eigen_energy (H := H) (S := trialSpace v) (x := lifted v x) (E := E)
    ((lifted_zero v x).not.mpr hx) ((equation_iff H v x _).mp he)

/-- Minimization is over the roots of the actual two matrices. Nonzero
physical span suffices, even if there are repeated columns. -/
theorem least_root (hH : H.IsHermitian) {y : State ι} (hy : y ∈ trialSpace v) (hn : y ≠ 0) :
    IsLeast {e : ℝ | IsRoot H v (e : ℂ)} (subspaceGroundEnergy (hamCLM H) (trialSpace v)) := by
  refine ⟨(root_iff_eigenvalue H v _).mpr (minimum_eigenvalue hH hy hn),?_⟩
  rintro e ⟨x,hx,he⟩
  exact (qlanczos_ground_energy_le_last_vector H _ (synthesize_mem v x)
    ((gram_kernel v x).not.mp hx)).trans_eq (root_energy hx he)

/-- The least physical root is attained by explicit coefficients and is no
larger than the energy of the last retained state. -/
theorem ground_bound (hH : H.IsHermitian) (j : κ) (hj : v j ≠ 0) :
    ∃ (E : ℝ) (x : κ → ℂ), IsLeast {e : ℝ | IsRoot H v (e : ℂ)} E ∧
      synthesize v x ≠ 0 ∧ energyMatrix H v *ᵥ x = (E : ℂ) • (gram ℂ v *ᵥ x) ∧
      (hamCLM H).rayleighQuotient (synthesize v x) = E ∧ E ≤ (hamCLM H).rayleighQuotient (v j) := by
  have h := least_root hH (mem_trial v j) hj
  obtain ⟨x,hx,he⟩ := h.1
  exact ⟨_,x,h,(gram_kernel v x).not.mp hx,he,root_energy hx he,
    qlanczos_ground_energy_le_last_vector H _ (mem_trial v j) hj⟩

end Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.Minimum
