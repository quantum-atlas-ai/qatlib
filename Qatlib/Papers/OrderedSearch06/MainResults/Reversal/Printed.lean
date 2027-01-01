/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Reversal.Even

@[expose] public section

/-!
# The normalized matrix and the two printed even blocks
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Reversal

open Finset Matrix
open scoped ComplexOrder
open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Papers.OrderedSearch06.LaurentDefs

variable {n : ℕ}

/-- Equation (35), including the normalization scalar. -/
def evenBasis (m : ℕ) := half • paperU m

/-- Conjugation by the normalized matrix cancels the factor of two in
the unnormalized block calculation. -/
theorem normalize {m : ℕ} {A B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ}
    (h : (paperU m)ᴴ * A * paperU m = (2:ℂ) • B) :
    (evenBasis m)ᴴ * A * evenBasis m = B := by
  have hr : star half = half := by simp [half]
  rw [evenBasis,conjTranspose_smul,hr,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,h,smul_smul,smul_smul,← sq,mul_comm _ (2:ℂ),twice,one_smul]

/-- The paper's printed even matrix is unitary. -/
theorem even_unitary (m : ℕ) :
    evenBasis m ∈ Matrix.unitaryGroup (Fin m ⊕ Fin m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]
  simpa only [Matrix.mul_one] using normalize (m := m) (A := 1) (B := 1)
    (by rw [Matrix.mul_one,paperU_conjTranspose_mul])

/-- The eigenvalues have the prescribed ordering in the printed basis. -/
theorem even_reversal (m : ℕ) :
    (evenBasis m)ᴴ * paperJ m * evenBasis m =
      fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0 (-1) :=
  normalize (paperU_conj_paperJ m)

/-- The full statement (37)–(39), for the original matrix on the
list. A and B are extracted from that matrix and satisfy both transpose
identities, the diagonalization and the two-sided PSD test. -/
theorem even_result {m : ℕ} {Q : Matrix (Fin (2*m)) (Fin (2*m)) ℂ}
    (h : counteridentity (2*m) * Q * counteridentity (2*m) = Q)
    (hs : IsRealSymmetric Q) :
    ∃ A B : Matrix (Fin m) (Fin m) ℂ,
      let P := Q.submatrix (halves m) (halves m)
      P = paperBlockQ m A B ∧ Aᵀ = A ∧ TwistedSymmetric m B ∧
      (evenBasis m)ᴴ * P * evenBasis m =
        fromBlocks (A+B*counteridentity m) 0 0 (A-B*counteridentity m) ∧
      (Q.PosSemidef ↔ (A+B*counteridentity m).PosSemidef ∧
        (A-B*counteridentity m).PosSemidef) := by
  obtain ⟨A,B,hQ,hA,hB⟩ := even_form h hs
  refine ⟨A,B,hQ,hA,hB,?_,?_⟩
  · rw [hQ]
    exact normalize (paperU_conj_blockQ m A B)
  · rw [← paperBlockQ_psd_iff,← hQ]
    refine ⟨fun hp => hp.submatrix _,fun hp => ?_⟩
    simpa using hp.submatrix (halves m).symm

end Qatlib.Papers.OrderedSearch06.MainResults.Reversal
