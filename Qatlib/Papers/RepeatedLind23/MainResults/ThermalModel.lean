/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.CollisionTrace
public import Qatlib.Foundations.Information.States.PureStateMath.QubitPauli
public import Qatlib.Foundations.Information.States.PureStateMath.PolymorphicPartialTrace

@[expose] public section

/-!
# Energy-diagonal qubit baths for Eqs. (12)–(17)

Allow an arbitrary coupling matrix and either sign of the bath frequency.
The population parameter covers a thermal state and the two pure limits.
The system Hamiltonian here is the portion used in a single interaction.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Thermal

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli

variable {D : ℕ}

/-- System and the one active bath qubit. -/
abbrev Joint (d : ℕ) := Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ

/-- The zero-level population is `p`. -/
def state (p : ℝ) : Operator 2 :=
  Matrix.diagonal fun b => if b = 0 then (p : ℂ) else 1 - (p : ℂ)

/-- Spin lowering with the matrix convention in Eq. (36). -/
def lower : Operator 2 := !![0,1;0,0]

/-- Qubit free Hamiltonian in Eq. (38). -/
def energy (ω : ℝ) : Operator 2 := (ω : ℂ) • pauliZ

/-- System and bath Hamiltonians extended by identities. -/
def free (H : Operator D) (ω : ℝ) : Joint D :=
  H ⊗ₖ (1 : Operator 2) + (1 : Operator D) ⊗ₖ energy ω

/-- The required ladder coupling in the derivation of Eq. (13). -/
def interaction (V : Operator D) : Joint D :=
  V ⊗ₖ lowerᴴ + Vᴴ ⊗ₖ lower

/-- The Hamiltonian supplied to the RI map at general coupling. -/
def joint (H V : Operator D) (ω g : ℝ) : Joint D :=
  free H ω + (g : ℂ) • interaction V

/-- The scaling in Eq. (17). -/
def limiting (H V : Operator D) (ω τ : ℝ) : Joint D :=
  joint H V ω (Real.sqrt τ)⁻¹

theorem state_trace (p : ℝ) : (state p).trace = 1 := by
  simp [state, Matrix.trace, Fin.sum_univ_two]

theorem state_density {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) : IsDensityOperator (state p) := by
  refine ⟨Matrix.PosSemidef.diagonal ?_, state_trace p⟩
  intro b
  change (0 : ℂ) ≤ if b = 0 then (p : ℂ) else 1 - p
  split
  · exact_mod_cast hp
  · exact sub_nonneg.mpr (by exact_mod_cast hp')

theorem energy_hermitian (ω : ℝ) : (energy ω).IsHermitian := by
  unfold energy Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, QubitPauli.pauliZ_conjTranspose]
  simp

theorem free_hermitian {H : Operator D} (hH : H.IsHermitian) (ω : ℝ) :
    (free H ω).IsHermitian := by
  unfold free Matrix.IsHermitian
  rw [Matrix.conjTranspose_add, Matrix.kroneckerMap_conjTranspose,
    Matrix.kroneckerMap_conjTranspose, hH.eq, (energy_hermitian ω).eq,
    Matrix.conjTranspose_one, Matrix.conjTranspose_one]

theorem interaction_hermitian (V : Operator D) : (interaction V).IsHermitian := by
  unfold interaction Matrix.IsHermitian
  rw [Matrix.conjTranspose_add, Matrix.kroneckerMap_conjTranspose,
    Matrix.kroneckerMap_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose, add_comm]

theorem joint_hermitian {H : Operator D} (hH : H.IsHermitian) (V : Operator D) (ω g : ℝ) :
    (joint H V ω g).IsHermitian := by
  unfold joint Matrix.IsHermitian
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, (free_hermitian hH ω).eq,
    (interaction_hermitian V).eq]
  simp

theorem discard (X : Operator D) (B : Operator 2) :
    (X ⊗ₖ B).traceRight = B.trace • X :=
  PolymorphicPartialTrace.partialTraceRight_kronecker X B

theorem stationary (ω p : ℝ) : energy ω * state p = state p * energy ω := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [energy, state, pauliZ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem free_action (H X : Operator D) (ω p : ℝ) :
    commutator (free H ω) (X ⊗ₖ state p) = (commutator H X) ⊗ₖ state p := by
  unfold RIBudgets.commutator free
  simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, stationary, add_sub_add_right_eq_sub]
  ext i j
  simp [sub_mul]

end Qatlib.Papers.RepeatedLind23.MainResults.Thermal
