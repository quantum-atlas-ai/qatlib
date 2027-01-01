/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.Pencil

/-!
# Physical spectrum of a possibly singular QLanczos pencil

The equation from p. 12 of arXiv:1901.07653v3 tests a residual against
every chosen state. Its physical roots are exactly the spectrum of H
orthogonally compressed to their span. No inverse of the overlap matrix
or full-rank hypothesis is needed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.Compression

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate ComplexOrder
open Module.End
open Pencil

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Matrix ι ι ℂ} {v : κ → State ι}

/-- The Hamiltonian followed by orthogonal projection onto the trial space. -/
def compress (H : Matrix ι ι ℂ) (S : Submodule ℂ (State ι)) : Module.End ℂ S :=
  S.orthogonalProjectionOnto.toLinearMap.comp ((hamCLM H).toLinearMap.comp S.subtype)

/-- Testing the compression on a retained state removes the projection. -/
theorem inner_compress (H : Matrix ι ι ℂ) {S : Submodule ℂ (State ι)} (x y : S) :
    ⟪x, compress H S y⟫_ℂ = ⟪(x : State ι), hamCLM H y⟫_ℂ :=
  S.inner_orthogonalProjectionOnto_eq_of_mem_left x (hamCLM H y)

/-- Orthogonal compression preserves Hermitian symmetry. -/
theorem symmetric (hH : H.IsHermitian) (S : Submodule ℂ (State ι)) :
    LinearMap.IsSymmetric (𝕜 := ℂ) (E := S) (compress H S) := by
  intro x y
  rw [inner_compress]
  exact (S.inner_orthogonalProjectionOnto_eq_of_mem_right y (hamCLM H x)).trans
    (ham_symmetric hH _ _)

/-- The compressed and physical Rayleigh quotients agree. -/
theorem rayleigh (H : Matrix ι ι ℂ) {S : Submodule ℂ (State ι)} (x : S) :
    RCLike.re ⟪compress H S x,x⟫_ℂ / ‖x‖^2 = (hamCLM H).rayleighQuotient x := by
  rw [show ⟪compress H S x,x⟫_ℂ = ⟪hamCLM H x,(x : State ι)⟫_ℂ from
    S.inner_orthogonalProjectionOnto_eq_of_mem_right x _]
  rfl

variable [Fintype κ]

/-- A coefficient vector regarded in the physical subspace. -/
def lifted (v : κ → State ι) (x : κ → ℂ) : trialSpace v :=
  ⟨synthesize v x,synthesize_mem v x⟩

omit [DecidableEq ι] in
/-- Exactly the null directions of S disappear when passing to the subspace. -/
theorem lifted_zero (v : κ → State ι) (x : κ → ℂ) :
    lifted v x = 0 ↔ gram ℂ v *ᵥ x = 0 := by
  rw [gram_kernel]
  exact ⟨fun he => congrArg Subtype.val he, fun he => Subtype.ext he⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Every physical trial vector has coefficients, even for redundant data. -/
theorem lifted_surjective (v : κ → State ι) : Function.Surjective (lifted v) := by
  intro y
  obtain ⟨c,hc⟩ := trial_iff.mp y.property
  exact ⟨c,Subtype.ext hc⟩

/-- The matrix equation is exactly the compressed eigen-equation after
synthesis. The two equations also agree on their spurious zero solutions. -/
theorem equation_iff (H : Matrix ι ι ℂ) (v : κ → State ι) (x : κ → ℂ) (e : ℂ) :
    energyMatrix H v *ᵥ x = e • (gram ℂ v *ᵥ x) ↔
      compress H (trialSpace v) (lifted v x) = e • lifted v x := by
  constructor
  · intro h
    apply Subtype.ext
    change (trialSpace v).starProjection (hamCLM H (synthesize v x)) = e • synthesize v x
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      ((trialSpace v).smul_mem e (synthesize_mem v x))
    have hi (i : κ) : ⟪v i,hamCLM H (synthesize v x) - e • synthesize v x⟫_ℂ = 0 := by
      rw [inner_sub_right, inner_smul_right, ← energy_action, ← gram_action, h,
        Pi.smul_apply, smul_eq_mul, sub_self]
    intro y hy
    obtain ⟨d,rfl⟩ := trial_iff.mp hy
    rw [← inner_conj_symm]
    unfold synthesize at hi ⊢
    simp only [sum_inner,inner_smul_left,hi,mul_zero,Finset.sum_const_zero,map_zero]
  · intro h
    funext i
    have hi := congrArg (fun y => ⟪(⟨v i,mem_trial v i⟩ : trialSpace v),y⟫_ℂ) h
    rw [inner_compress] at hi
    change _ = ⟪v i,e • synthesize v x⟫_ℂ at hi
    rw [inner_smul_right] at hi
    rw [energy_action, Pi.smul_apply, gram_action]
    exact hi

/-- A physical root is precisely an eigenvalue of the compression. -/
theorem root_iff_eigenvalue (H : Matrix ι ι ℂ) (v : κ → State ι) (e : ℂ) :
    IsRoot H v e ↔ (compress H (trialSpace v)).HasEigenvalue e := by
  constructor
  · rintro ⟨x,hx,he⟩
    exact hasEigenvalue_of_hasEigenvector (x := lifted v x)
      ⟨mem_eigenspace_iff.mpr ((equation_iff H v x e).mp he),(lifted_zero v x).not.mpr hx⟩
  · intro h
    obtain ⟨y,hy⟩ := h.exists_hasEigenvector
    obtain ⟨x,rfl⟩ := lifted_surjective v y
    exact ⟨x,(lifted_zero v x).not.mp hy.2,(equation_iff H v x e).mpr hy.apply_eq_smul⟩

/-- The entire physical root set coincides with the compressed spectrum. -/
theorem roots_eq_spectrum (H : Matrix ι ι ℂ) (v : κ → State ι) :
    {e | IsRoot H v e} = spectrum ℂ (compress H (trialSpace v)) := by
  ext e
  exact (root_iff_eigenvalue H v e).trans hasEigenvalue_iff_mem_spectrum

/-- In the Hermitian case no nonreal physical root is lost by minimizing
over real energies. -/
theorem root_real (hH : H.IsHermitian) {e : ℂ} (he : IsRoot H v e) :
    (e.re : ℂ) = e :=
  RCLike.conj_eq_iff_re.mp ((symmetric hH _).conj_eigenvalue_eq_self
    ((root_iff_eigenvalue H v e).mp he))

end Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.Compression
