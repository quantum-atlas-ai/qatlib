/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.EnergyLevel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite spectral filters preserving the physical search subspace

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

/-- Multiply each coordinate in the Hermitian eigenbasis by a function
of its energy. A repeated energy always has the same multiplier. -/
def select (h : H.IsHermitian) (w : ℝ → ℂ) (x : EuclideanSpace ℂ V) :=
  h.eigenvectorBasis.repr.symm (WithLp.toLp 2 fun j =>
    w (h.eigenvalues j)*h.eigenvectorBasis.repr x j)

/-- Coordinates of a filtered state. -/
theorem select_at (h : H.IsHermitian) (w : ℝ → ℂ) (x : EuclideanSpace ℂ V) (i : V) :
    h.eigenvectorBasis.repr (select h w x) i =
      w (h.eigenvalues i)*h.eigenvectorBasis.repr x i := by
  rw [select,LinearIsometryEquiv.apply_symm_apply]

/-- The original Hamiltonian acts diagonally in its orthonormal eigenbasis. -/
theorem action_at (h : H.IsHermitian) (x : EuclideanSpace ℂ V) (i : V) :
    h.eigenvectorBasis.repr (op H x) i =
      (h.eigenvalues i:ℂ)*h.eigenvectorBasis.repr x i := by
  exact Qatlib.Foundations.MatrixAlgebra.SpectralPerturb.PhaseResidual.action_repr
    h.eigenvectorBasis (op H).toLinearMap h.eigenvalues (basis_level h) x i

/-- Polynomial interpolation by removing one distinct energy at a time.
The conclusion holds even when an energy has multiplicity greater than one. -/
theorem restricted_filter (h : H.IsHermitian) {S : Submodule ℂ (EuclideanSpace ℂ V)}
    (hS : ∀ x ∈ S, op H x ∈ S) (L : Finset ℝ) (w : ℝ → ℂ)
    (hx : x ∈ S) (hs : ∀ j, h.eigenvalues j ∉ L → h.eigenvectorBasis.repr x j = 0) :
    select h w x ∈ S := by
  classical
  induction L using Finset.induction_on generalizing w x with
  | empty =>
    have he : select h w x = 0 := by
      apply h.eigenvectorBasis.repr.injective
      ext1 i
      rw [select_at,hs i (by simp),mul_zero,map_zero]
      rfl
    rw [he]
    exact S.zero_mem
  | @insert a L ha ih =>
    let z := op H x - (a:ℂ) • x
    let q := fun t : ℝ => (w t - w a) / ((t:ℂ)-a)
    have hz : z ∈ S := S.sub_mem (hS x hx) (S.smul_mem _ hx)
    have at_z : ∀ i, h.eigenvectorBasis.repr z i =
        ((h.eigenvalues i:ℂ)-a) * h.eigenvectorBasis.repr x i := by
      intro i
      unfold z
      rw [map_sub,map_smul,PiLp.sub_apply,action_at,PiLp.smul_apply,
        smul_eq_mul,sub_mul]
    have h₀ : ∀ j, h.eigenvalues j ∉ L → h.eigenvectorBasis.repr z j = 0 := by
      intro j hj
      rw [at_z]
      by_cases he : h.eigenvalues j = a
      · rw [he,sub_self,zero_mul]
      rw [hs j (by simp [he,hj]),mul_zero]
    have he : select h w x = w a • x + select h q z := by
      apply h.eigenvectorBasis.repr.injective
      ext1 i
      rw [select_at,map_add,map_smul,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
        select_at,at_z,← mul_assoc (q _)]
      by_cases ht : h.eigenvalues i = a
      · rw [ht,sub_self,mul_zero,zero_mul,add_zero]
      have hn : (h.eigenvalues i:ℂ)-a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ht)
      unfold q
      rw [div_mul_cancel₀ _ hn,sub_mul]
      abel
    rw [he]
    exact S.add_mem (S.smul_mem _ hx) (ih q hz h₀)

/-- Invariance under one Hermitian generator implies invariance under
arbitrary finite spectral selection. -/
theorem select_mem (h : H.IsHermitian) {S : Submodule ℂ (EuclideanSpace ℂ V)}
    (hS : ∀ x ∈ S, op H x ∈ S) (hx : x ∈ S) (w : ℝ → ℂ) : select h w x ∈ S := by
  classical
  exact restricted_filter h hS (Finset.univ.image h.eigenvalues) w hx
    (fun j hj => False.elim (hj (Finset.mem_image_of_mem _ (Finset.mem_univ j))))

end Qatlib.Papers.WongMultimark16.Search.Physical
