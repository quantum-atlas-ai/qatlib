/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Marked
public import Qatlib.Foundations.Operator.Matrices.MatrixAlgebra.SpectralPerturb
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Locating a true energy using the entire physical eigenbasis

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V] {F : Finset V} {x y u v : EuclideanSpace ℂ V}
variable {a b c d q E t γ δ ε : ℝ} {H : Matrix V V ℂ} {T : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V}

open Qatlib.Foundations.MatrixAlgebra.SpectralPerturb.PhaseResidual

/-- A real energy of the physical Hamiltonian, witnessed by a unit state. -/
def Level (H : Matrix V V ℂ) (a : ℝ) :=
  ∃ x : EuclideanSpace ℂ V, ‖x‖ = 1 ∧ op H x = (a:ℂ) • x

/-- The chosen real eigenvalues act through the actual evolution generator. -/
theorem basis_level (h : H.IsHermitian) (i : V) :
    op H (h.eigenvectorBasis i) = (h.eigenvalues i:ℂ) • h.eigenvectorBasis i := by
  ext1 j
  rw [at_vertex,h.mulVec_eigenvectorBasis,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul]
  exact Complex.real_smul

/-- A nonzero test vector has a nonzero physical spectral component. -/
theorem positive_mass (h : H.IsHermitian) (hx : 0 < ‖x‖) :
    ∃ j, 0 < ‖h.eigenvectorBasis.repr x j‖^2 := by
  by_contra! hn
  have ht := Finset.sum_nonpos (s := Finset.univ) (fun j _ => hn j)
  rw [repr_norm_sum] at ht
  exact (pow_pos hx 2).not_ge ht

/-- A residual bound on an arbitrary nonzero vector implies an actual
energy within that error divided by the norm. -/
theorem nearby_level (h : H.IsHermitian) (hx : 0 < ‖x‖) (ha : 0 ≤ a)
    (he : ‖op H x - (E:ℂ) • x‖ ≤ a * ‖x‖) :
    ∃ e₀ : ℝ, Level H e₀ ∧ |e₀-E| ≤ a := by
  by_contra! hn
  have hd : ∀ j : V, a^2 < (h.eigenvalues j-E)^2 := by
    intro j
    have hl := hn (h.eigenvalues j)
      ⟨h.eigenvectorBasis j,h.eigenvectorBasis.orthonormal.norm_eq_one j,basis_level h j⟩
    exact (pow_lt_pow_left₀ hl ha (by decide : (2:ℕ) ≠ 0)).trans_eq (sq_abs _)
  have hr : ‖op H x - (E:ℂ) • x‖^2 =
      ∑ j, (h.eigenvalues j-E)^2 * ‖h.eigenvectorBasis.repr x j‖^2 :=
    residual_norm_sq h.eigenvectorBasis (op H).toLinearMap h.eigenvalues (basis_level h) x E
  have hs := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [hr,mul_pow,← repr_norm_sum h.eigenvectorBasis x,Finset.mul_sum] at hs
  refine hs.not_gt (Finset.sum_lt_sum (fun j _ =>
    mul_le_mul_of_nonneg_right (hd j).le (sq_nonneg _)) ?_)
  obtain ⟨j,hj⟩ := positive_mass h hx
  exact ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_right (hd j) hj⟩

end Qatlib.Papers.WongMultimark16.Search.Physical
