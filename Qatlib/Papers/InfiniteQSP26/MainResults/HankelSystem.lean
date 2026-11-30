/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith

/-!
# Invertibility of the finite Riemann–Hilbert–Weiss system

[AlexisEtAl2026], Eqs. (50)–(51) and Section 5.3
([arXiv:2407.05634v3](https://arxiv.org/html/2407.05634v3#S3.SS3)).
The off-diagonal blocks come from the same pure imaginary Hankel matrix.
The resulting skew-Hermitian part contributes no real cross term, so the
system has a unique solution for every right-hand side and a residual bound
in the Euclidean norm.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Qatlib.Papers.InfiniteQSP26.MainResults

/-- The truncated Hankel matrix in Eq. (50), with imaginary Fourier coefficients. -/
noncomputable def imaginaryHankel (d k n : ℕ) (c : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i.val + j.val + k ≤ d then Complex.I * (c (i.val + j.val + k) : ℂ)
    else 0

/-- Symmetry and the imaginary coefficients make the Hankel matrix skew-Hermitian. -/
theorem imaginary_hankel_conjTranspose (d k n : ℕ) (c : ℕ → ℝ) :
    (imaginaryHankel d k n c)ᴴ = -imaginaryHankel d k n c := by
  ext i j
  simp only [imaginaryHankel, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.neg_apply,
    Nat.add_comm j.val i.val]
  split <;> simp

/-- The skew-Hermitian part of the finite linear system. -/
noncomputable def hankelCoupling (d k n : ℕ) (c : ℕ → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 0 (-imaginaryHankel d k n c) (-imaginaryHankel d k n c) 0

/-- Eq. (50) in the finite coefficient space. -/
noncomputable def hankelSystem (d k n : ℕ) (c : ℕ → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  1 + hankelCoupling d k n c

/-- The identity shift has the two diagonal identity blocks in Eq. (50). -/
theorem hankel_system_blocks (d k n : ℕ) (c : ℕ → ℝ) :
    hankelSystem d k n c =
      Matrix.fromBlocks 1 (-imaginaryHankel d k n c) (-imaginaryHankel d k n c) 1 := by
  ext i j : 1
  rcases i with i | i <;> rcases j with j | j <;>
    simp [hankelSystem, hankelCoupling, Matrix.one_apply]

private theorem hankel_coupling_adjoint (d k n : ℕ) (c : ℕ → ℝ) :
    (hankelCoupling d k n c).toEuclideanLin.adjoint = -(hankelCoupling d k n c).toEuclideanLin := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← map_neg]
  congr 1
  simp [hankelCoupling, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg,
    imaginary_hankel_conjTranspose]

/-- The identity shift adds the squared norm of the coupling to the squared input norm. -/
theorem hankel_system_norm_sq (d k n : ℕ) (c : ℕ → ℝ) (x : EuclideanSpace ℂ (Fin n ⊕ Fin n)) :
    ‖(hankelSystem d k n c).toEuclideanLin x‖ ^ 2 =
      ‖x‖ ^ 2 + ‖(hankelCoupling d k n c).toEuclideanLin x‖ ^ 2 := by
  let S := (hankelCoupling d k n c).toEuclideanLin
  have hS : S.adjoint = -S := hankel_coupling_adjoint d k n c
  have h := LinearMap.adjoint_inner_left S x x
  rw [hS, LinearMap.neg_apply, inner_neg_left] at h
  have hre : (⟪x, S x⟫_ℂ).re = 0 := by
    have hneg := congrArg Complex.re h
    rw [Complex.neg_re] at hneg
    have hsym := inner_re_symm (𝕜 := ℂ) (S x) x
    change (⟪S x, x⟫_ℂ).re = (⟪x, S x⟫_ℂ).re at hsym
    linarith
  rw [hankelSystem, map_add, LinearMap.add_apply]
  have h1 : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).toEuclideanLin x = x := by
    ext i
    simp [Matrix.toLpLin]
  rw [h1, norm_add_sq (𝕜 := ℂ)]
  change ‖x‖ ^ 2 + 2 * (⟪x, S x⟫_ℂ).re + ‖S x‖ ^ 2 = _
  rw [hre, mul_zero, add_zero]

/-- The system solution has an a posteriori Euclidean residual bound. -/
theorem hankel_system_residual_bound (d k n : ℕ) (c : ℕ → ℝ)
    (x y : EuclideanSpace ℂ (Fin n ⊕ Fin n)) :
    ‖x - y‖ ≤ ‖(hankelSystem d k n c).toEuclideanLin x - (hankelSystem d k n c).toEuclideanLin y‖ := by
  rw [← map_sub]
  have h := hankel_system_norm_sq d k n c (x - y)
  nlinarith [norm_nonneg ((hankelSystem d k n c).toEuclideanLin (x - y)),
    norm_nonneg (x - y), sq_nonneg ‖(hankelCoupling d k n c).toEuclideanLin (x - y)‖]

/-- Each right-hand side, including the coefficient vector in Eq. (51), has a unique solution. -/
theorem hankel_system_exists_unique (d k n : ℕ) (c : ℕ → ℝ) (b : EuclideanSpace ℂ (Fin n ⊕ Fin n)) :
    ∃! x, (hankelSystem d k n c).toEuclideanLin x = b := by
  let A := (hankelSystem d k n c).toEuclideanLin
  have hA : Function.Injective A := by
    intro x y he
    have h := hankel_system_residual_bound d k n c x y
    change A x = A y at he
    change ‖x - y‖ ≤ ‖A x - A y‖ at h
    rw [he, sub_self, norm_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hA b
  exact ⟨x, hx, fun y hy => hA (hy.trans hx.symm)⟩

end Qatlib.Papers.InfiniteQSP26.MainResults
