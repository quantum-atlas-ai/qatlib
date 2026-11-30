/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Tactic.Abel

/-!
# Block coordinates of the real symplectic Lie algebra

The phase-space index is a sum of two copies of the mode index. With
Mathlib's canonical symplectic form, a real infinitesimal symplectic
matrix is uniquely determined by an arbitrary upper-left block and
two symmetric off-diagonal blocks. The Pauli basis and its Hilbert–Schmidt
orthogonality are separate results.
-/

@[expose] public section

open scoped Matrix

namespace Qatlib.Foundations.SymplecticMath

variable {ι : Type*}

/-- Assemble the three free blocks of an infinitesimal symplectic matrix. -/
def symplecticLieBlocks (A B C : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks A B C (-Aᵀ)

/-- Equality of the assembled matrices determines each of the three input blocks. -/
theorem symplecticLieBlocks_eq_iff {A B C A' B' C' : Matrix ι ι ℝ} :
    symplecticLieBlocks A B C = symplecticLieBlocks A' B' C' ↔ A = A' ∧ B = B' ∧ C = C' := by
  rw [symplecticLieBlocks, symplecticLieBlocks, Matrix.fromBlocks_inj]
  constructor
  · rintro ⟨hA, hB, hC, _⟩
    exact ⟨hA, hB, hC⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl⟩

variable [DecidableEq ι] [Fintype ι]

/-- The infinitesimal preservation equation for the canonical real symplectic form. -/
def IsInfinitesimalSymplectic (X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) : Prop :=
  Xᵀ * Matrix.J ι ℝ + Matrix.J ι ℝ * X = 0

/-- The preservation equation forces a negative transpose on the second diagonal
and symmetry on both off-diagonal blocks. -/
theorem infinitesimalSymplectic_fromBlocks_iff (A B C D : Matrix ι ι ℝ) :
    IsInfinitesimalSymplectic (Matrix.fromBlocks A B C D) ↔
      D = -Aᵀ ∧ Bᵀ = B ∧ Cᵀ = C := by
  simp only [IsInfinitesimalSymplectic, Matrix.J, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul, zero_add, add_zero, Matrix.fromBlocks_add]
  have hz : (Matrix.fromBlocks (0 : Matrix ι ι ℝ) 0 0 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) = 0 :=
    Matrix.fromBlocks_zero
  rw [← hz, Matrix.fromBlocks_inj]
  constructor
  · rintro ⟨h11, h12, _, h22⟩
    have hsum : Aᵀ + D = 0 := neg_eq_zero.mp (by simpa [neg_add, add_comm] using h12)
    have hD : D = -Aᵀ := by
      calc
        D = (Aᵀ + D) - Aᵀ := by abel
        _ = -Aᵀ := by simp [hsum]
    have hB : B - Bᵀ = 0 := by simpa [sub_eq_add_neg, add_comm] using h22
    have hC : Cᵀ - C = 0 := by simpa [sub_eq_add_neg] using h11
    exact ⟨hD, (sub_eq_zero.mp hB).symm, sub_eq_zero.mp hC⟩
  · rintro ⟨rfl, hB, hC⟩
    simp [hB, hC]

/-- The block parametrization covers exactly all infinitesimal symplectic matrices. -/
theorem infinitesimalSymplectic_iff_exists_blocks (X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    IsInfinitesimalSymplectic X ↔
      ∃ A B C : Matrix ι ι ℝ, Bᵀ = B ∧ Cᵀ = C ∧ X = symplecticLieBlocks A B C := by
  constructor
  · intro h
    have hr : IsInfinitesimalSymplectic
        (Matrix.fromBlocks X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂) :=
      (Matrix.fromBlocks_toBlocks X).symm ▸ h
    obtain ⟨hD, hB, hC⟩ := (infinitesimalSymplectic_fromBlocks_iff _ _ _ _).mp hr
    refine ⟨X.toBlocks₁₁, X.toBlocks₁₂, X.toBlocks₂₁, hB, hC, ?_⟩
    calc
      X = Matrix.fromBlocks X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂ :=
        (Matrix.fromBlocks_toBlocks X).symm
      _ = symplecticLieBlocks X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₁ := by
        rw [hD, symplecticLieBlocks]
  · rintro ⟨A, B, C, hB, hC, rfl⟩
    exact (infinitesimalSymplectic_fromBlocks_iff A B C (-Aᵀ)).mpr ⟨rfl, hB, hC⟩

/-- Two phase-space copies of a `2^n`-mode index have `2 * 2^n` coordinates. -/
theorem card_qubit_symplectic_indices (n : ℕ) :
    Fintype.card (Fin (2 ^ n) ⊕ Fin (2 ^ n)) = 2 * 2 ^ n := by
  simp [Fintype.card_sum, two_mul]

end Qatlib.Foundations.SymplecticMath
