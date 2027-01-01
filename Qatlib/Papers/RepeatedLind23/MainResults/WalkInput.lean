/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SignalWalk
public import Qatlib.Papers.RepeatedLind23.MainResults.SignalEncoding
public import Qatlib.Papers.RepeatedLind23.MainResults.ThermalGenerator
public import Qatlib.Papers.RepeatedLind23.MainResults.AppendixChecks

@[expose] public section

/-!
# A physical spin model with three distinct SELECT phases

For Eqs. (35)–(39) take the system terms I, diag(i,1) and diag(−i,1),
one bath of frequency zero and the spin coupling Z. All coefficients of
the system list are positive and their sum of unitaries is Hermitian.
The normalized joint Hamiltonian has an interior eigenvalue for every
positive step duration.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.WalkInput

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Papers.RepeatedLind23.MainResults.Signal
open Qatlib.Concepts.LindbladFlow.GkslSemigroup

/-- The three distinct eigenphases of the system terms on the first basis vector. -/
def phase (j : Fin 3) : ℂ := if j = 0 then 1 else if j = 1 then Complex.I else -Complex.I

/-- Every system term acts trivially on the second basis state. -/
def gate (j : Fin 3) : Operator 2 :=
  Matrix.diagonal fun b => if b = 0 then phase j else 1

/-- All three phase gates are unitary. -/
theorem gate_unitary (j : Fin 3) : gate j ∈ Matrix.unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]
  ext x y
  fin_cases j <;> fin_cases x <;> fin_cases y <;>
    norm_num [gate,phase,Matrix.mul_apply,Fin.sum_univ_two,Matrix.diagonal_apply,
      Matrix.conjTranspose_apply,Matrix.one_apply,Complex.I_sq]

/-- The supplied system list. -/
def system : Terms 2 3 := ⟨fun _ => 1,gate,gate_unitary⟩

/-- A nonzero ladder coupling. -/
def spin : Terms 2 1 := ⟨fun _ => 1,fun _ => pauliZ,fun _ => pauliZ_unitary⟩

/-- The three system terms sum to the Hermitian matrix diag(1,3). -/
theorem system_sum : system.op = !![1,0;0,3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Terms.op,system,gate,phase,Fin.sum_univ_succ,Matrix.diagonal_apply]

/-- The actual free system Hamiltonian is Hermitian. -/
theorem system_hermitian : system.op.IsHermitian := by
  rw [system_sum]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

/-- The system and bath realize the generator in Eq. (15) with the infinite-temperature state. -/
theorem realized :
    IsDensityOperator (Thermal.state (1/2)) ∧
    ∃ G : GKSL 2, G.ham = system.op ∧
      Thermal.Matches G (fun _ : Fin 1 => spin.op) (fun _ => 1/2) := by
  exact ⟨Thermal.state_density (by norm_num) (by norm_num),
    Thermal.realize system_hermitian _ (fun _ => by norm_num)⟩

/-- The complete spin Hamiltonian appearing in one pulse. -/
def hamiltonian (τ : ℝ) := Thermal.limiting (Thermal.share 1 system.op) spin.op 0 τ

/-- The coupling in the joint Hamiltonian is Z tensored with X. -/
theorem spin_eq : Thermal.interaction spin.op = pauliZ ⊗ₖ pauliX := by
  have hz : spin.op = pauliZ := by simp [Terms.op,spin]
  rw [hz]
  exact Appendix.spin_form QubitPauli.pauliZ_conjTranspose

/-- The target eigenvector is the system basis state zero and a plus bath. -/
def input := TensorState (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) (Uniform (Fin 2))

/-- The input is a unit vector. -/
theorem input_normalized : Normalized input :=
  normalized_tensorState (normalized_ket _) (normalized_uniform (by simp))

/-- The eigenvalue before normalization is 1 + 1/√τ. -/
theorem input_eigen (τ : ℝ) :
    hamiltonian τ *ᵥ input = ((1 + (Real.sqrt τ)⁻¹ : ℝ) : ℂ) • input := by
  unfold hamiltonian Thermal.limiting Thermal.joint
  rw [spin_eq,system_sum]
  ext ⟨i,b⟩
  fin_cases i <;> fin_cases b <;>
    simp [Thermal.free,Thermal.energy,Thermal.share,pauliX,pauliZ,
      Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.one_apply,
      input,TensorState,Qatlib.Foundations.PureStateMath.Ket,Uniform] <;> ring

/-- Coefficients in the supplied system and spin expansion. -/
def coefficients (τ : ℝ) := weight 1 system spin 0 τ

/-- The total mass of the actual decomposition, including the adjoint interaction. -/
theorem total_mass (τ : ℝ) :
    coefficientMass (coefficients τ) = 3 + 2 / Real.sqrt τ := by
  rw [coefficients,mass]
  norm_num [interactionMass,coefficientMass,system,spin]

/-- The coefficient mass is positive for every step. -/
theorem mass_positive (τ : ℝ) : 0 < coefficientMass (coefficients τ) := by
  rw [total_mass]; positivity

/-- The eigenvalue of the normalized encoded block. -/
def value (τ : ℝ) := (1 + (Real.sqrt τ)⁻¹) / coefficientMass (coefficients τ)

/-- This eigenbranch lies strictly inside the signal interval. -/
theorem interior (τ : ℝ) : 0 < value τ ∧ value τ < 1 := by
  unfold value
  rw [total_mass]
  have h : 0 ≤ (Real.sqrt τ)⁻¹ := by positivity
  exact ⟨by positivity,(div_lt_one (by positivity : 0 < 3 + 2 / Real.sqrt τ)).2
    (by rw [div_eq_mul_inv]; linarith)⟩

/-- Normalizing the joint operator gives the specified eigenvalue. -/
theorem normalized_eigen (τ : ℝ) :
    ((coefficientMass (coefficients τ) : ℂ)⁻¹ • hamiltonian τ) *ᵥ input =
        (value τ : ℂ) • input := by
  rw [Matrix.smul_mulVec,input_eigen,smul_smul,value,Complex.ofReal_div,div_eq_mul_inv,mul_comm]

end Qatlib.Papers.RepeatedLind23.MainResults.WalkInput
