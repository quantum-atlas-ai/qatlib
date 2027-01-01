/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.JumpFactor.Gram
import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-!
# Bounding the total squared row mass of the compressed jump list
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.JumpFactor

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.LocalPauli (combine)
open Qatlib.Concepts.BlockEncoding.EncodingCore

variable {D n k m p q r : ℕ}

/-- Sum of the squared absolute values of all coefficients. -/
def energy (C : Matrix (Fin m) (Fin q) ℂ) := ∑ i, ∑ j, ‖C i j‖^2

/-- The contribution of the jump list to Eq. (7). -/
def mass (C : Matrix (Fin m) (Fin q) ℂ) := ∑ i, coefficientMass (C i)^2

theorem energy_eq (C : Matrix (Fin m) (Fin q) ℂ) :
    energy C = (Matrix.trace (Cᴴ*C)).re := by
  rw [energy,Finset.sum_comm]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.star_def,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
    Complex.re_sum,Complex.ofReal_re]

theorem energy_le (C : Matrix (Fin m) (Fin q) ℂ) : energy C ≤ mass C :=
  Finset.sum_le_sum fun i _ =>
    Finset.sum_sq_le_sq_sum_of_nonneg (f:=fun j => ‖C i j‖) (fun _ _ => norm_nonneg _)

theorem mass_le (C : Matrix (Fin m) (Fin q) ℂ) : mass C ≤ q*energy C := by
  rw [mass,energy,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [Finset.card_univ,Fintype.card_fin,coefficientMass] using
    (sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun j => ‖C i j‖))

/-- Factoring the coefficient Gram matrix can increase the
normalization of the jump part by at most the alphabet size. -/
theorem compression {C : Matrix (Fin m) (Fin q) ℂ} {R : Matrix (Fin p) (Fin q) ℂ}
    (h : Rᴴ*R = Cᴴ*C) : mass R ≤ q*mass C := by
  refine (mass_le R).trans ?_
  rw [energy_eq,h,←energy_eq]
  exact mul_le_mul_of_nonneg_left (energy_le _) (Nat.cast_nonneg _)

theorem replace (U : Fin q → Operator D) (C : Matrix (Fin m) (Fin q) ℂ) :
    ∃ R : Matrix (Fin q) (Fin q) ℂ,
      gain (jumps U R) = gain (jumps U C) ∧ mass R ≤ q*mass C := by
  obtain ⟨R,h⟩ := factor C
  exact ⟨R,same_gain U h,compression h⟩

end Qatlib.Papers.LindbladSim16.MainResults.JumpFactor
