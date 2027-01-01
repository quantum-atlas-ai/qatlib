/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Reversal.Blocks

@[expose] public section

/-!
# Real symmetry and positivity in the two block coordinates
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Reversal

open Finset Matrix
open scoped ComplexOrder
open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Papers.OrderedSearch06.LaurentDefs

variable {n : ℕ}

/-- Being symmetric and Hermitian simultaneously singles out exactly
the real symmetric matrices used in the source SDP. -/
theorem real_iff (M : Matrix (Fin n) (Fin n) ℂ) :
    IsRealSymmetric M ↔ Mᵀ = M ∧ Mᴴ = M := by
  constructor
  · rintro ⟨ht,hr⟩
    refine ⟨ht,?_⟩
    ext i j
    have he : M j i = M i j := congrFun (congrFun ht i) j
    rw [conjTranspose_apply,he]
    exact Complex.conj_eq_iff_im.mpr (hr i j)
  · rintro ⟨ht,hc⟩
    refine ⟨ht,fun i j => ?_⟩
    have he : M j i = M i j := congrFun (congrFun ht i) j
    have h := congrFun (congrFun hc i) j
    rw [conjTranspose_apply,he] at h
    exact Complex.conj_eq_iff_im.mp h

/-- The common transform is a real orthogonal matrix. -/
theorem adjoint (n : ℕ) : (transform n)ᴴ = (transform n)ᵀ := by
  ext i j
  exact real_entry j i

/-- Congruence by any real matrix preserves the two symmetries. -/
theorem congruence {α β : Type*} [Fintype α] (U : Matrix α β ℂ) (hu : Uᴴ = Uᵀ)
    {M : Matrix α α ℂ} (h : Mᵀ = M ∧ Mᴴ = M) :
    (Uᴴ * M * U)ᵀ = Uᴴ * M * U ∧ (Uᴴ * M * U)ᴴ = Uᴴ * M * U := by
  constructor
  · rw [hu,transpose_mul,transpose_mul,transpose_transpose,h.1,Matrix.mul_assoc]
  · rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,h.2,Matrix.mul_assoc]

/-- Real symmetry is preserved in both directions, including for
indefinite input matrices. -/
theorem forward_real (M : Matrix (Fin n) (Fin n) ℂ) :
    IsRealSymmetric M ↔ (forward M)ᵀ = forward M ∧ (forward M)ᴴ = forward M := by
  rw [real_iff]
  refine ⟨congruence _ (adjoint n),fun h => ?_⟩
  have he : ((transform n)ᴴ)ᴴ = ((transform n)ᴴ)ᵀ := by
    rw [conjTranspose_conjTranspose,adjoint,transpose_transpose]
  have g := congruence _ he h
  rw [conjTranspose_conjTranspose] at g
  change (backward (forward M))ᵀ = backward (forward M) ∧
    (backward (forward M))ᴴ = backward (forward M) at g
  rwa [reconstruct] at g

/-- A block diagonal matrix has the two symmetries exactly when
both of its diagonal blocks are real symmetric. -/
theorem blocks_real (A : Matrix (Fin ((n+1)/2)) (Fin ((n+1)/2)) ℂ)
    (B : Matrix (Fin (n/2)) (Fin (n/2)) ℂ) :
    ((blocks (n := n) A B)ᵀ = blocks A B ∧ (blocks A B)ᴴ = blocks A B) ↔
      IsRealSymmetric A ∧ IsRealSymmetric B := by
  simp only [blocks,fromBlocks_transpose,fromBlocks_conjTranspose,transpose_zero,
    conjTranspose_zero,fromBlocks_inj,real_iff,true_and]
  exact and_and_and_comm

/-- Positive semidefiniteness is also preserved in both directions. -/
theorem forward_psd (M : Matrix (Fin n) (Fin n) ℂ) :
    M.PosSemidef ↔ (forward M).PosSemidef := by
  refine ⟨fun h => h.conjTranspose_mul_mul_same _,fun h => ?_⟩
  have he : (backward (forward M)).PosSemidef := h.mul_mul_conjTranspose_same _
  rwa [reconstruct] at he

end Qatlib.Papers.OrderedSearch06.MainResults.Reversal
