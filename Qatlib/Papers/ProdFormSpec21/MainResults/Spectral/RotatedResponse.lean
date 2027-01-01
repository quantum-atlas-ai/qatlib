/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.RobustResponse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Interference amplitudes for repeated conjugating pulses
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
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
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath.QubitPauli

/-- Z evolution of duration t conjugated by the two
outer pulses at step duration δ. -/
def rotatedEvolution (δ t : ℝ) :=
  HamiltonianEvolution pauliX δ *
    (HamiltonianEvolution pauliZ t * HamiltonianEvolution pauliX (-δ))

/-- All internal X pulses cancel in the actual repeated
three-layer word. -/
theorem rotated_power (δ : ℝ) (L : ℕ) :
    productStep δ conjugateList ^ L = rotatedEvolution δ (L*δ) := by
  have he : productStep δ conjugateList = rotatedEvolution δ δ := by
    simp [productStep,conjugateList,rotatedEvolution,negative_generator]
  induction L with
  | zero =>
    simp only [pow_zero,rotatedEvolution,Nat.cast_zero,zero_mul,hamiltonianEvolution_zero,
      one_mul,← hamiltonianEvolution_add,add_neg_cancel]
  | succ L ih =>
    rw [pow_succ,ih,he]
    simp only [rotatedEvolution,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (HamiltonianEvolution pauliX (-δ)) (HamiltonianEvolution pauliX δ),
      hamiltonianEvolution_neg,one_mul,← Matrix.mul_assoc (HamiltonianEvolution pauliZ _),
      ← hamiltonianEvolution_add,show L*δ+δ = ((L+1:ℕ):ℝ)*δ by push_cast;ring]

/-- On the two X eigenstates the in-phase amplitude
is unchanged, while the opposite one acquires a relative
phase determined by the step duration. -/
theorem rotated_pair (δ t : ℝ) :
    response (rotatedEvolution δ t) 1 = Real.cos t ∧
    response (rotatedEvolution δ t) (-1) = phase (-2*δ)*(-(Real.sin t:ℂ)*Complex.I) := by
  constructor
  · rw [response,rotatedEvolution,act_mul,balanced_analyzer,act_mul,(balanced_x _).1,
      neg_neg,map_smul,inner_smul_right,← mul_assoc,← phase_add,neg_add_cancel,
      show phase 0 = 1 by simp [phase],one_mul]
    exact (z_pair t).1
  rw [response,rotatedEvolution,act_mul,balanced_analyzer,act_mul,(balanced_x _).2,
    map_smul,inner_smul_right,← mul_assoc,← phase_add,show -δ + -δ = -2*δ by ring]
  exact congrArg (phase (-2*δ) * ·) (z_pair t).2

/-- The quadrature amplitude includes an off-diagonal
factor even though both energy shifts vanish identically. -/
theorem rotated_quadrature (δ t : ℝ) :
    response (rotatedEvolution δ t) Complex.I =
      (1+Complex.I)/2*((Real.cos t:ℂ)-phase (-2*δ)*(Real.sin t:ℂ)) := by
  rw [quadrature_response,(rotated_pair _ _).1,(rotated_pair _ _).2]
  have h : (1-Complex.I)*Complex.I = 1+Complex.I := by
    rw [sub_mul,one_mul,Complex.I_mul_I]
    ring
  linear_combination -phase (-2*δ)*(Real.sin t:ℂ)/2*h

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
