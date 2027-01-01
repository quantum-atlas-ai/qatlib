/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Decomposition.Rows
import Mathlib.Tactic.Module

@[expose] public section

/-!
# The exact m + 1 rows of the simulator

One common label space has an identity branch, q linear branches, and
m q² ordered pairs for the no-jump rate. Jump rows use only the q linear
branches. Unused labels have coefficient zero.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Decomposition

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP

variable {D m q : ℕ}

/-- A common indicator space for all the rows of Eq. (37). -/
abbrev Label (m q : ℕ) := Unit ⊕ Fin q ⊕ (Fin m × Fin q × Fin q)

theorem label_count : Fintype.card (Label m q) = 1 + q + m*q^2 := by
  simp only [Label,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,Fintype.card_prod]
  ring

/-- The fiducial indicator label, corresponding to the identity. -/
def zeroLabel (m q : ℕ) : Label m q := .inl ()

namespace Lists

variable (L : Lists D m q)

/-- Scalar weights with the signs and Hamiltonian phase absorbed. -/
def coeff (t : ℝ) : Option (Fin m) → Label m q → ℂ
  | none, .inl _ => 1
  | none, .inr (.inl k) => (-Complex.I * (t : ℂ)) * L.energy.coeff k
  | none, .inr (.inr (j,k,l)) =>
    (-(t : ℂ) / 2) * (star ((L.jumps j).coeff k) * (L.jumps j).coeff l)
  | some j, .inr (.inl k) => (Real.sqrt t : ℂ) * (L.jumps j).coeff k
  | some _, .inl _ => 0
  | some _, .inr (.inr _) => 0

/-- Unitary factors used by the multiplexed selection gate. -/
def gate : Option (Fin m) → Label m q → Operator D
  | none, .inl _ => 1
  | none, .inr (.inl k) => L.energy.gate k
  | none, .inr (.inr (j,k,l)) => ((L.jumps j).gate k)ᴴ * (L.jumps j).gate l
  | some j, .inr (.inl k) => (L.jumps j).gate k
  | some _, .inl _ => 1
  | some _, .inr (.inr _) => 1

theorem gate_unitary (j : Option (Fin m)) (a : Label m q) :
    L.gate j a ∈ Matrix.unitaryGroup _ ℂ := by
  rcases j with _ | j <;> rcases a with _ | k | ⟨b,u,v⟩
  · exact one_mem _
  · exact L.energy.unitary k
  · exact mul_mem (adjoint_unitary ((L.jumps b).unitary u)) ((L.jumps b).unitary v)
  · exact one_mem _
  · exact (L.jumps j).unitary k
  · exact one_mem _

/-- A unitary expansion of the Euler Kraus family in the original labels. -/
def rows (t : ℝ) : Rows D (Option (Fin m)) (Label m q) :=
  ⟨L.coeff t,L.gate,L.gate_unitary⟩

theorem rows_jump (t : ℝ) (j : Fin m) :
    (L.rows t).op (some j) = L.spec.kraus t (some j) := by
  simp only [Rows.op,rows,Fintype.sum_sum_type,
    coeff,gate,zero_smul,Finset.sum_const_zero,zero_add,add_zero,Spec.kraus,spec,
    Terms.op,Finset.smul_sum,smul_smul]

private theorem adjoint_pair (u : Terms D q) :
    u.opᴴ * u.op = ∑ k, star (u.coeff k) •
      ∑ l, u.coeff l • ((u.gate k)ᴴ * u.gate l) := by
  rw [Terms.op,Matrix.conjTranspose_sum,Finset.sum_mul]
  simp only [Finset.mul_sum,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [smul_comm]

theorem rows_drift (t : ℝ) :
    (L.rows t).op none = L.spec.kraus t none := by
  simp only [Rows.op,rows,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_unique,
    coeff,gate,one_smul,Spec.kraus,Spec.drift,spec,gram,
    mul_smul,← Finset.smul_sum,adjoint_pair]
  unfold Terms.op
  module

/-- All branch sums agree with the prescribed short step, including
zero rows and the degenerate list of width zero. -/
theorem rows_eq (t : ℝ) : (L.rows t).op = L.spec.kraus t := by
  funext j
  cases j with
  | none => exact L.rows_drift t
  | some j => exact L.rows_jump t j

end Lists

end Qatlib.Papers.LindbladSim16.MainResults.Decomposition
