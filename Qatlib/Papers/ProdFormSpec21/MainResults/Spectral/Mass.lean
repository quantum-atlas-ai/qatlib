/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.PairBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Layer mass and signed first-order correction for the specified product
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


/-- The list is in matrix product order throughout the
second-order calculation. -/
def HermitianLayers (xs : List (Matrix (Fin D) (Fin D) ℂ)) :=
  ∀ A ∈ xs, A.IsHermitian

/-- Total layer mass, the sum of the operator norms. -/
def mass : List (Matrix (Fin D) (Fin D) ℂ) → ℝ
  | [] => 0
  | A::xs => ‖A‖ + mass xs

/-- Sum of norms of commutators with the remaining layers.
This is at most the sum over all ordered pairs. -/
def budget : List (Matrix (Fin D) (Fin D) ℂ) → ℝ
  | [] => 0
  | A::xs => ‖pfComm A xs.sum‖ + budget xs

/-- Signed commutator sum in the written matrix order.
Multiplying it by −t²/2 gives the leading step error. -/
def leading : List (Matrix (Fin D) (Fin D) ℂ) → Matrix (Fin D) (Fin D) ℂ
  | [] => 0
  | A::xs => pfComm A xs.sum + leading xs

/-- Removing one layer preserves the physical hypothesis. -/
theorem HermitianLayers.tail (h : HermitianLayers (F::xs)) : HermitianLayers xs :=
  fun A ha => h A (List.mem_cons_of_mem _ ha)

/-- The head of the nonempty family is Hermitian. -/
theorem HermitianLayers.head (h : HermitianLayers (F::xs)) : F.IsHermitian :=
  h _ List.mem_cons_self

/-- The full summed Hamiltonian is Hermitian. -/
theorem HermitianLayers.total (h : HermitianLayers xs) : xs.sum.IsHermitian := by
  induction xs with
  | nil => exact isHermitian_zero
  | cons A xs ih => exact h.head.add (ih h.tail)

/-- The norm of the true Hamiltonian is at most the layer mass. -/
theorem mass_bound (xs : List (Matrix (Fin D) (Fin D) ℂ)) :
    ‖xs.sum‖ ≤ mass xs := by
  induction xs with
  | nil => simp [mass]
  | cons A xs ih =>
    rw [List.sum_cons,mass]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

/-- The signed commutator coefficient is bounded by its norm budget. -/
theorem leading_bound (xs : List (Matrix (Fin D) (Fin D) ℂ)) :
    ‖leading xs‖ ≤ budget xs := by
  induction xs with
  | nil => simp [leading,budget]
  | cons A xs ih =>
    rw [leading,budget]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

/-- A convenient simultaneous nonnegativity statement for the
two actual layer sums. -/
theorem sums_nonneg (xs : List (Matrix (Fin D) (Fin D) ℂ)) :
    0 ≤ mass xs ∧ 0 ≤ budget xs :=
  ⟨(norm_nonneg _).trans (mass_bound xs),(norm_nonneg _).trans (leading_bound xs)⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
