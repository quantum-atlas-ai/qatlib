/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Reversal.Reduction

@[expose] public section

/-!
# The even block form applies to every reversal-invariant symmetric matrix
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Reversal

open Finset Matrix
open scoped ComplexOrder
open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Papers.OrderedSearch06.LaurentDefs

variable {n : ℕ}

variable {m : ℕ}

/-- Identify the first and second half of the list with their own indices. -/
def halves (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2*m) :=
  finSumFinEquiv.trans (finCongr (two_mul m).symm)

/-- Reversal exchanges the halves and reverses the local index. -/
theorem rev_halves (m : ℕ) :
    (counteridentity (2*m)).submatrix (halves m) (halves m) = paperJ m := by
  ext i j
  cases i <;> cases j <;>
    simp [submatrix_apply,paperJ,counteridentity,Fin.ext_iff,halves] <;>
    first | omega | (split_ifs <;> first | omega | rfl)

/-- Conjugation by the block counteridentity interchanges the opposite
submatrices and reverses the two indices inside each. -/
theorem flip (A B C D : Matrix (Fin m) (Fin m) ℂ) :
    paperJ m * fromBlocks A B C D * paperJ m =
      fromBlocks (counteridentity m * D * counteridentity m)
        (counteridentity m * C * counteridentity m)
        (counteridentity m * B * counteridentity m)
        (counteridentity m * A * counteridentity m) := by
  simp [paperJ,fromBlocks_multiply]

/-- Equation (37), including the two transpose constraints. -/
theorem shape (Q : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)
    (h : paperJ m * Q * paperJ m = Q) (hs : Qᵀ = Q) :
    ∃ A B : Matrix (Fin m) (Fin m) ℂ,
      Q = paperBlockQ m A B ∧ Aᵀ = A ∧ TwistedSymmetric m B := by
  rw [← fromBlocks_toBlocks Q] at h hs ⊢
  rw [flip,fromBlocks_inj] at h
  rw [fromBlocks_transpose,fromBlocks_inj] at hs
  refine ⟨Q.toBlocks₁₁,Q.toBlocks₁₂,?_,hs.1,?_⟩
  · rw [paperBlockQ,fromBlocks_inj]
    exact ⟨rfl,rfl,h.2.2.1.symm,h.2.2.2.symm⟩
  · rw [TwistedSymmetric,hs.2.2.1]
    exact h.2.1.symm

/-- Obtain the block form directly from a real symmetric matrix on
the original ordered list, with no block structure as a hypothesis. -/
theorem even_form {Q : Matrix (Fin (2*m)) (Fin (2*m)) ℂ}
    (h : counteridentity (2*m) * Q * counteridentity (2*m) = Q)
    (hs : IsRealSymmetric Q) :
    ∃ A B : Matrix (Fin m) (Fin m) ℂ,
      Q.submatrix (halves m) (halves m) = paperBlockQ m A B ∧
      Aᵀ = A ∧ TwistedSymmetric m B := by
  apply shape
  · rw [← rev_halves,submatrix_mul_equiv,submatrix_mul_equiv,h]
  · exact congrArg (fun A => Matrix.submatrix A (halves m) (halves m)) hs.1

end Qatlib.Papers.OrderedSearch06.MainResults.Reversal
