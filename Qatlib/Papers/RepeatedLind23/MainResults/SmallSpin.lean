/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.AppendixChecks
public import Qatlib.Papers.RepeatedLind23.MainResults.PairedSteps
public import Qatlib.Papers.RepeatedLind23.MainResults.ThermalSingle

@[expose] public section

/-!
# An energy-diagonal example at small Hamiltonian strength

For a positive scale `g`, the free bath Hamiltonian is `−g Z`. Its
interaction couples one system level to the Pauli X axis of the bath.
The diagonal bath state is independent of the coupling magnitude.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.SmallSpin

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Appendix
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath (lowering lowering_norm)
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal (Joint)
open Qatlib.Papers.Dissipative15.Truncation
open Qatlib.Concepts.ReferenceError.RefTraceError

/-- Normalized population at the lower bath energy. -/
def bath := Thermal.state (3/4)

theorem density : IsDensityOperator bath := Thermal.state_density (by norm_num) (by norm_num)

/-- Hermitian system operator selecting the first level. -/
def jump (g : ℝ) := (g : ℂ) • topState

theorem hermitian (g : ℝ) : (jump g).IsHermitian :=
  top_state.1.isHermitian.smul (by simp [IsSelfAdjoint])

theorem projector : topState * topState = topState ∧
    topState * lowering = lowering ∧ lowering * topState = 0 := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [topState,Thermal.state,lowering,Matrix.mul_apply,Fin.sum_univ_two]

/-- Single dephasing jump, with no system free evolution. -/
def model (g : ℝ) : GKSL 2 where
  ham := 0
  hamHermitian := Matrix.isHermitian_zero
  jumps j := if j = 0 then jump g else 0

theorem dephase (g : ℝ) (X : Operator 2) :
    lindbladMap (model g) X = lindbladTerm (jump g) X := by
  change lindbladApply (model g) X = _
  unfold lindbladApply
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · simp only [model, ite_true, Matrix.zero_mul, Matrix.mul_zero, sub_zero, smul_zero,
      zero_add,lindbladTerm,Matrix.mul_assoc]
  · intro j _ hj
    simp [model,hj]

theorem matched (g : ℝ) :
    Thermal.Matches (model g) (fun _ : Fin 1 => jump g) (fun _ => 3/4) := by
  intro X
  rw [dephase, Fin.sum_univ_one, Thermal.noise_formula,(hermitian g).eq,
    ← add_smul, add_sub_cancel, one_smul]
  simp [model,Thermal.drift,RIBudgets.commutator]

theorem eigen (g : ℝ) :
    lindbladMap (model g) lowering = ((-g^2/2 : ℝ) : ℂ) • lowering := by
  rw [dephase,jump,Thermal.jump_scale,lindbladTerm,top_state.1.isHermitian.eq,
    projector.2.1,projector.2.2,projector.1,projector.2.1,projector.2.2]
  simp only [Complex.star_def,Complex.conj_ofReal]
  push_cast
  module

theorem jump_norm (g : ℝ) : ‖jump g‖ ≤ |g| := by
  have hp : ‖topState‖ ≤ 1 := by
    have h : ‖topState‖ = ‖topState‖ ^ 2 := by
      have hc := CStarRing.norm_star_mul_self (x := topState)
      rw [Matrix.star_eq_conjTranspose,top_state.1.isHermitian.eq,projector.1] at hc
      rwa [sq]
    nlinarith
  rw [jump,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) hp

theorem strength (g : ℝ) : Thermal.strength (model g).ham (jump g) (-g) = |g| := by
  have he : ‖Thermal.energy (-g)‖ = |g| := by
    rw [Thermal.energy,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_neg,z_norm,mul_one]
  have hi : ‖Thermal.interaction (jump g)‖ ≤ |g| := by
    rw [spin_form (hermitian g),l2_norm_kronecker,
      CStarRing.norm_of_mem_unitary QubitPauli.pauliX_unitary,mul_one]
    exact jump_norm g
  rw [Thermal.strength,gamma,he,max_eq_left hi,show (model g).ham = 0 by rfl,
    norm_zero,max_eq_right (abs_nonneg _)]

end Qatlib.Papers.RepeatedLind23.MainResults.SmallSpin
