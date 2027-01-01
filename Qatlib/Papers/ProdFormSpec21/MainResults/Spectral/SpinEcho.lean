/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.RobustCounterexample
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Mixing
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SignedCell
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A one-qubit echo testing the meaning of local normalization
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

/-- The X pulse equals the scalar cosine times identity plus
the signed Pauli term. -/
theorem pulse_x_formula (t : ℝ) :
    HamiltonianEvolution pauliX t = (Real.cos t:ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (-(Real.sin t:ℂ)*Complex.I) • pauliX := by
  obtain ⟨ha,hb⟩ := x_eigenstates t
  rw [map_add,phase_trig,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg] at ha
  rw [map_sub,phase_trig] at hb
  apply matrix_ext computational
  intro i
  rw [map_add,_root_.add_apply,map_smul,map_smul,_root_.smul_apply,_root_.smul_apply,act_one]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · rw [x_interchange.1]
    linear_combination (norm := module) (1/2:ℂ) • ha + (1/2:ℂ) • hb
  rw [x_interchange.2]
  linear_combination (norm := module) (1/2:ℂ) • ha - (1/2:ℂ) • hb

/-- An X flip reverses the sign of a Z pulse. -/
theorem flip_z (t : ℝ) :
    pauliX * HamiltonianEvolution pauliZ t = HamiltonianEvolution pauliZ (-t)*pauliX := by
  apply matrix_ext computational
  intro i
  rw [act_mul,act_mul,eigenphase (z_energies i),map_smul]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · rw [x_interchange.1,eigenphase (z_energies 1)]
    simp [zEnergy]
  rw [x_interchange.2,eigenphase (z_energies 0)]
  simp [zEnergy]

/-- Only the cosine component of the X pulse survives the
difference produced by reversing the Z pulse. -/
theorem echo_difference (s t : ℝ) :
    HamiltonianEvolution pauliX s * HamiltonianEvolution pauliZ t -
      HamiltonianEvolution pauliZ (-t) * HamiltonianEvolution pauliX s =
      (Real.cos s:ℂ) • (HamiltonianEvolution pauliZ t - HamiltonianEvolution pauliZ (-t)) := by
  rw [pulse_x_formula,add_mul,mul_add,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_smul,one_mul,mul_one,flip_z,smul_sub]
  abel

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
