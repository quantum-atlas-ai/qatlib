/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Diagonal
public import Qatlib.Concepts.Search.Finding.WalkFind.WalkSpectrum.NormalSpectralPerturbationQuan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Actual unitary and Hermitian spectral bases
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Foundations.PureStateMath.BornBridge
open scoped InnerProductSpace
variable {u v w z : EuclideanSpace ℂ ι} {a b c : ℂ}
variable {e f : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)} {i j : ι} {J K : Finset ι}


/-- Spectral theorem for an actual finite-dimensional
unitary. All eigenvalue moduli are certified directly from
the norm-preserving action. -/
theorem unitary_basis {D : ℕ} {S : Matrix (Fin D) (Fin D) ℂ}
    (hs : S ∈ unitaryGroup (Fin D) ℂ) :
    ∃ (f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))) (r : Fin D → ℂ),
      Diagonalizes S f r ∧ ∀ j, ‖r j‖ = 1 := by
  have h₁ : Sᴴ*S = 1 := mem_unitaryGroup_iff'.mp hs
  have h₂ : S*Sᴴ = 1 := mem_unitaryGroup_iff.mp hs
  obtain ⟨f,r,hr⟩ := Qatlib.Concepts.WalkFind.WalkSpectrum.normal_euclidean_eigenbasis
    D S (h₁.trans h₂.symm)
  have hd : Diagonalizes S f r := hr
  refine ⟨f,r,hd,fun j => ?_⟩
  have hh := act_unitary hs (f j)
  rwa [hd j,norm_smul,f.orthonormal.1 j,mul_one] at hh

/-- The spectral decomposition of a Hermitian energy matrix,
expressed by a basis and real labels. -/
def Energies (H : Matrix ι ι ℂ) (e : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (u : ι → ℝ) := Diagonalizes H e (fun i => (u i:ℂ))

/-- Every finite Hermitian matrix has this representation in
the physical state space used by the product circuit. -/
theorem hermitian_basis (hh : H.IsHermitian) :
    Energies H hh.eigenvectorBasis hh.eigenvalues := by
  intro i
  apply WithLp.ofLp_injective 2
  change H *ᵥ (hh.eigenvectorBasis i).ofLp =
    (hh.eigenvalues i:ℂ) • (hh.eigenvectorBasis i).ofLp
  simpa only [RCLike.real_smul_eq_coe_smul] using! hh.mulVec_eigenvectorBasis i

/-- A unit eigenvector's energy is bounded by the operator norm. -/
theorem Energies.bounded {u : ι → ℝ} (hh : Energies H e u) (i : ι) :
    |u i| ≤ ‖H‖ := by
  have he := act_le H (e i)
  rw [hh i,norm_smul,Complex.norm_real,Real.norm_eq_abs,e.orthonormal.1 i,mul_one,mul_one] at he
  exact he

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
