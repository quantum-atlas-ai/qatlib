/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.StepExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform second-order expansion of the actual complete layer product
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


/-- Arithmetic for the three residuals at a recursive step. -/
theorem collect_cubic {c d : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hd : 0 ≤ d) :
    (3*t^3*y*d + 3*t^3*(x+y)*c) + t^3/2*x*d ≤
       3*t^3*(x+y)*(c+d) := by
  linarith only [show 0 ≤ t^3*x*d from by positivity]

/-- The true matrix product has a uniform cubic residual
bounded by three times the layer mass times the commutator
budget. No assumption about effective eigenvalue regularity
is required. -/
theorem list_cubic (h : HermitianLayers xs) (ht : 0 ≤ t) :
    ‖corrected xs t‖ ≤ 3*t^3 * mass xs * budget xs := by
  induction xs with
  | nil => simp [corrected,errorTerm,productStep,leading,mass,budget,HamiltonianEvolution]
  | cons F xs ih =>
    have hp := (pair_bound h.head h.tail.total ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mass_bound xs)) (by positivity)) (norm_nonneg _))
    rw [corrected_cons,mass,budget]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) (extra_error h.head ht xs)).trans ?_
    rw [CStarRing.norm_mem_unitary_mul _ (hamiltonianEvolution_unitary h.head t)]
    exact (add_le_add (add_le_add (ih h.tail) hp) le_rfl).trans
      (collect_cubic ht (norm_nonneg _) (sums_nonneg xs).2)

/-- When both layer sums scale at most linearly in a size
parameter, the cubic coefficient is explicitly quadratic
in that size. -/
theorem cubic_linear_mass (h : HermitianLayers xs) (ht : 0 ≤ t)
    (hm : mass xs ≤ x) (hb : budget xs ≤ y) :
    ‖corrected xs t‖ ≤ 3*t^3*x*y := by
  obtain ⟨h₁,h₂⟩ := sums_nonneg xs
  have hx := h₁.trans hm
  refine (list_cubic h ht).trans ?_
  gcongr

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
