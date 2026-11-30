/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The residual phase in Haah's Laurent factorization

The primitive factors in §3.1 all evaluate to the identity at one. For an
already supplied factorization, inversion parity therefore determines the
shape of the residual matrix, and its omission has an exact norm cost.

## References

* [Haah2019]
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Qatlib.Papers.QSPHaah19

/-- The primitive Laurent factor associated with a projector. -/
noncomputable def laurentFactor (t : ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  t • P + t⁻¹ • (1 - P)

/-- Every primitive factor is the identity at Laurent parameter one. -/
@[simp] theorem laurentFactor_one (P : Matrix (Fin 2) (Fin 2) ℂ) :
    laurentFactor 1 P = 1 := by
  rw [laurentFactor, inv_one, one_smul, one_smul, add_sub_cancel]

/-- Evaluating a supplied Laurent word at one recovers its left prefactor. -/
theorem laurentWord_at_one (E : Matrix (Fin 2) (Fin 2) ℂ)
    (ps : List (Matrix (Fin 2) (Fin 2) ℂ)) :
    E * (ps.map (laurentFactor 1)).prod = E := by
  induction ps with
  | nil => simp
  | cons P ps ih => simpa only [List.map_cons, List.prod_cons, laurentFactor_one, one_mul] using ih

/-- The off-diagonal parity and special unitarity force a diagonal residual
phase. Its squared operator distance from the identity equals twice the real
defect of the upper-left entry. -/
theorem residualPhase_of_antiReciprocal
    (F : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (E : Matrix (Fin 2) (Fin 2) ℂ)
    (ps : List (Matrix (Fin 2) (Fin 2) ℂ))
    (hword : ∀ t, F t = E * (ps.map (laurentFactor t)).prod)
    (h01 : ∀ t, F t⁻¹ 0 1 = -F t 0 1)
    (h10 : ∀ t, F t⁻¹ 1 0 = -F t 1 0)
    (hunit : (F 1).conjTranspose * F 1 = 1)
    (hdet : (F 1).det = 1) :
    F 1 = E ∧
      E = Matrix.diagonal ![E 0 0, (starRingEnd ℂ) (E 0 0)] ∧
      ‖E 0 0‖ = 1 ∧ ‖E - 1‖ ^ 2 = 2 * (1 - (E 0 0).re) := by
  have he : F 1 = E := (hword 1).trans (laurentWord_at_one E ps)
  have hzero (z : ℂ) (hz : z = -z) : z = 0 := by
    linear_combination hz / 2
  have hz01 : E 0 1 = 0 := hzero _ (by simpa only [inv_one, he] using h01 1)
  have hz10 : E 1 0 = 0 := hzero _ (by simpa only [inv_one, he] using h10 1)
  rw [he] at hdet hunit
  have hprod : E 0 0 * E 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hz01, hz10, zero_mul, sub_zero] using hdet
  have hu := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) hunit
  have hnormMul : E 0 0 * (starRingEnd ℂ) (E 0 0) = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hz10, mul_comm] using hu
  have hnormSq : ‖E 0 0‖ ^ 2 = 1 := by
    rw [Complex.mul_conj'] at hnormMul
    exact_mod_cast hnormMul
  have hnorm : ‖E 0 0‖ = 1 := by
    nlinarith [norm_nonneg (E 0 0)]
  have hu0 : E 0 0 ≠ 0 := by
    intro h
    simp [h] at hprod
  have hv : E 1 1 = (starRingEnd ℂ) (E 0 0) :=
    mul_left_cancel₀ hu0 (hprod.trans hnormMul.symm)
  have hdiag : E = Matrix.diagonal ![E 0 0, (starRingEnd ℂ) (E 0 0)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, hz01, hz10, hv]
  refine ⟨he, hdiag, hnorm, ?_⟩
  let v : Fin 2 → ℂ := ![E 0 0, (starRingEnd ℂ) (E 0 0)] - 1
  have hd : E - 1 = Matrix.diagonal v := by
    calc
      E - 1 = Matrix.diagonal ![E 0 0, (starRingEnd ℂ) (E 0 0)] - 1 :=
        congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A - 1) hdiag
      _ = Matrix.diagonal ![E 0 0, (starRingEnd ℂ) (E 0 0)] -
          Matrix.diagonal (1 : Fin 2 → ℂ) := by rw [Matrix.diagonal_one']
      _ = Matrix.diagonal v := Matrix.diagonal_sub _ _
  have hvNorm : ‖v‖ = ‖E 0 0 - 1‖ := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro i
      fin_cases i
      · exact le_rfl
      · change ‖(starRingEnd ℂ) (E 0 0) - 1‖ ≤ ‖E 0 0 - 1‖
        have h := map_sub (starRingEnd ℂ) (E 0 0) 1
        rw [map_one] at h
        rw [← h, Complex.norm_conj]
    · exact norm_le_pi_norm v 0
  rw [hd, Matrix.l2_opNorm_diagonal, hvNorm, Complex.sq_norm, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  rw [Complex.sq_norm, Complex.normSq_apply] at hnormSq
  nlinarith

end Qatlib.Papers.QSPHaah19
