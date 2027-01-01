/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Cancellation
public import Qatlib.Foundations.Information.States.PureStateMath.QubitPauli
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Checking the sign in the three-layer example on page 4
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {xs ys : List (Matrix (Fin D) (Fin D) ℂ)}
open Qatlib.Foundations.PureStateMath.QubitPauli

/-- A three-layer presentation of a prescribed Hamiltonian,
with the first two layers chosen freely. -/
def three (F G R : Matrix (Fin D) (Fin D) ℂ) := [F,G,R-F-G]

/-- The sum is exactly the prescribed target. -/
theorem three_sum (F G R : Matrix (Fin D) (Fin D) ℂ) : (three F G R).sum = R := by
  simp only [three,List.sum_cons,List.sum_nil,add_zero]
  abel

/-- The source construction has Hermitian physical layers. -/
theorem three_physical (hf : F.IsHermitian) (hg : G.IsHermitian) (hr : R.IsHermitian) :
    HermitianLayers (three F G R) := by
  intro A ha
  simp only [three,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact hf
  · exact hg
  exact (hr.sub hf).sub hg

/-- The leading term in the written order simplifies to the
pair bracket plus a commutator with the target. -/
theorem three_leading (F G R : Matrix (Fin D) (Fin D) ℂ) :
    leading (three F G R) = pfComm F G + pfComm (F+G) R := by
  simp only [three,leading,List.sum_cons,List.sum_nil,pfComm]
  noncomm_ring

/-- The sum with the larger index on the left used in (10)
and Appendix E has the opposite sign to the matrix-order sum. -/
theorem larger_first (F G R : Matrix (Fin D) (Fin D) ℂ) :
    pfComm G F + pfComm (R-F-G) F + pfComm (R-F-G) G = -leading (three F G R) := by
  rw [three_leading]
  unfold pfComm
  noncomm_ring

/-- The Pauli X and Y commutator in the standard convention. -/
theorem xy_bracket : pfComm pauliX pauliY = (2*Complex.I) • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pfComm,pauliX,pauliY,pauliZ,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

/-- The signed coefficient following the general formula on
page 3. Its off-diagonal part has a minus sign when the
commutator is written with X+Y first. -/
theorem corrected_sign (R : Matrix (Fin 2) (Fin 2) ℂ) :
    (Complex.I/2) • (pfComm pauliY pauliX + pfComm (R-pauliX-pauliY) pauliX +
      pfComm (R-pauliX-pauliY) pauliY) =
      (-Complex.I/2) • pfComm (pauliX+pauliY) R + pauliZ := by
  rw [larger_first,three_leading,xy_bracket,smul_neg,← neg_smul,smul_add,← mul_smul]
  rw [show -(Complex.I/2)*(2*Complex.I) = 1 by
    rw [show -(Complex.I/2)*(2*Complex.I) = -(Complex.I*Complex.I) by ring,
      Complex.I_mul_I,neg_neg],one_smul,add_comm,neg_div]

/-- The displayed plus sign in the three-layer example fails
already for a single qubit with diagonal target Z. -/
theorem sign_difference :
    (Complex.I/2) • (pfComm pauliY pauliX + pfComm (pauliZ-pauliX-pauliY) pauliX +
      pfComm (pauliZ-pauliX-pauliY) pauliY) ≠
      (Complex.I/2) • pfComm (pauliX+pauliY) pauliZ + pauliZ := by
  rw [corrected_sign]
  intro he
  have hh := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 0 1).im) he
  norm_num [pfComm,pauliX,pauliY,pauliZ,Matrix.mul_apply,Fin.sum_univ_two,Complex.div_re,
    Complex.div_im,Complex.mul_re,Complex.mul_im,Complex.normSq_apply] at hh

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
