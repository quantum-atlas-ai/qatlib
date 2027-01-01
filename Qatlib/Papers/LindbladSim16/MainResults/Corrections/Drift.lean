/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Euler.FirstOrder
public import Qatlib.Papers.LindbladSim16.MainResults.Reset.Iterate
public import Qatlib.Papers.RepeatedLind23.MainResults.CoherentGenerator
import Mathlib.Tactic.Module

@[expose] public section

/-!
# Qubit tests of the generator and rate formulas

One Pauli rotation attains the missing factor in Eq. (32). A transverse
Hamiltonian and a projection jump exhibit the commutator in Eq. (38).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Corrections

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath
open Qatlib.Foundations.PureStateMath.QubitPauli

/-- A single Z term and one zero jump, both of Pauli width one. -/
def rotation : Spec 2 1 := ⟨pauliZ,pauliZ_conjTranspose,fun _ => 0⟩

theorem rotation_size : rotation.size = 1 := by
  simp [Spec.size,rotation,l2_norm_unitary_eq_one QubitPauli.pauliZ_unitary]

theorem rotation_action :
    rotation.generator lowering = ((-2 : ℂ)*Complex.I) • lowering := by
  rw [Spec.generator_apply,Spec.drift_adjoint,Spec.drift,gain_apply]
  simp only [rotation,gram,Matrix.conjTranspose_zero,Matrix.zero_mul,Finset.sum_const_zero,
    smul_zero,sub_zero,Matrix.smul_mul,Matrix.mul_smul,lowering_left,lowering_right,add_zero]
  module

/-- Full diamond norm two on an input of size one. The matrix unit
tests Eq. (33) as well as the comparison in Eqs. (32) and (45). -/
theorem rotation_speed : rotation.speed = 2 := by
  apply le_antisymm
  · simpa only [rotation_size,mul_one] using rotation.speed_le
  · have h := Reset.test rotation.speed_nonneg rotation.speed_eq.ge lowering
    rw [rotation_action,Matrix.traceNorm_smul,lowering_norm,mul_one,mul_one,
      norm_mul,Complex.norm_I,mul_one,norm_neg,Complex.norm_ofNat] at h
    exact h

theorem equation32_false : ¬ finiteDiamondNorm rotation.generator ≤
    ENNReal.ofReal rotation.size := by
  rw [← rotation.speed_eq,rotation_speed,rotation_size,
    ENNReal.ofReal_le_ofReal_iff zero_le_one]
  norm_num

/-- The projection onto state one, equal to (I - Z)/2. -/
def projection : Operator 2 := !![0,0;0,1]

theorem projection_pauli :
    projection = (1/2 : ℂ) • (1 : Operator 2) + (1/2 : ℂ) • (-pauliZ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [projection,pauliZ,Matrix.one_apply]

/-- X Hamiltonian with a single projection jump. -/
def transverse : Spec 2 1 := ⟨pauliX,pauliX_conjTranspose,fun _ => projection⟩

theorem transverse_rate : gram transverse.jump = projection := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram,transverse,projection,Matrix.mul_apply,Fin.sum_univ_two]

/-- The off-diagonal entry of the omitted term is nonzero. -/
theorem equation38_false :
    (∑ j, (transverse.kraus 1 j)ᴴ * transverse.kraus 1 j) - 1 ≠
      transverse.ham^2 + (1/4 : ℂ) • (gram transverse.jump)^2 := by
  rw [Spec.step_gram _ zero_le_one,Complex.ofReal_one,one_pow,one_smul,
    add_sub_cancel_left,Spec.drift_gram,transverse_rate]
  intro h
  have hc := congrArg (fun M : Operator 2 => (M 0 1).im) h
  norm_num [transverse,pauliX,projection,sq,Matrix.mul_apply,Fin.sum_univ_two] at hc

end Qatlib.Papers.LindbladSim16.MainResults.Corrections
