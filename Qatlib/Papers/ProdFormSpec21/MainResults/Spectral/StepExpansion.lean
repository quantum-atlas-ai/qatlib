/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Mass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An exact recursion for the leading residual of the full product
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


/-- Single-pass error after removing the leading commutator
contribution. No logarithm or spectral assumption enters here. -/
def errorTerm (xs : List (Matrix (Fin D) (Fin D) ℂ)) (t : ℝ) :=
  productStep t xs - HamiltonianEvolution xs.sum t

/-- The second correction is formed with a real scalar. -/
def corrected (xs : List (Matrix (Fin D) (Fin D) ℂ)) (t : ℝ) :=
  errorTerm xs t + (t^2/2) • leading xs

/-- Split off the leftmost gate and the exact tail evolution. -/
theorem error_cons (F : Matrix (Fin D) (Fin D) ℂ)
    (xs : List (Matrix (Fin D) (Fin D) ℂ)) (t : ℝ) :
    errorTerm (F::xs) t = HamiltonianEvolution F t * errorTerm xs t +
      (HamiltonianEvolution F t * HamiltonianEvolution xs.sum t -
        HamiltonianEvolution (F+xs.sum) t) := by
  unfold errorTerm productStep
  rw [List.map_cons,List.prod_cons,List.sum_cons,mul_sub]
  abel

/-- The standard global pairwise error can be sharpened to the
commutator-with-tail budget for the same ordered layer circuit. -/
theorem list_first (h : HermitianLayers xs) (t : ℝ) :
    ‖errorTerm xs t‖ ≤ t^2/2 * budget xs := by
  induction xs with
  | nil => simp [errorTerm,productStep,budget,HamiltonianEvolution]
  | cons F xs ih =>
    rw [error_cons,budget]
    refine (norm_add_le _ _).trans ?_
    rw [CStarRing.norm_mem_unitary_mul _ (hamiltonianEvolution_unitary h.head t)]
    exact (add_le_add (ih h.tail) (pair_first h.head h.tail.total t)).trans_eq (by ring)

/-- The full corrected error splits into two smaller corrected
errors and a product with an extra first-order difference. -/
theorem corrected_cons (F : Matrix (Fin D) (Fin D) ℂ)
    (xs : List (Matrix (Fin D) (Fin D) ℂ)) (t : ℝ) :
    corrected (F::xs) t = HamiltonianEvolution F t * corrected xs t +
      pairRest F xs.sum t - (t^2/2) • ((HamiltonianEvolution F t-1) * leading xs) := by
  rw [corrected,corrected,error_cons,leading,smul_add,pairRest,
    mul_add,Matrix.mul_smul,sub_mul,one_mul,smul_sub]
  abel

/-- The uncorrected time dependence of the leftmost gate costs
at most a mixed product of one layer norm and the tail budget. -/
theorem extra_error (hf : F.IsHermitian) (ht : 0 ≤ t)
    (xs : List (Matrix (Fin D) (Fin D) ℂ)) :
    ‖(t^2/2) • ((HamiltonianEvolution F t - 1)*leading xs)‖ ≤
      t^3/2 * ‖F‖ * budget xs := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul (identity_distance hf ht) (leading_bound xs) (norm_nonneg _)
      (by positivity))) (by positivity)) ?_
  exact le_of_eq (by ring)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
