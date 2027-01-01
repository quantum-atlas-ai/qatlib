/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Rate
public import Qatlib.Papers.RepeatedLind23.MainResults.SignalLabels

@[expose] public section

/-!
# Weighted unitary input lists

A phased Pauli list is a special case. These results use only unitarity,
so they also apply to arbitrary finite sums of unitaries with the same
coefficient budget.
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

/-- The data in Eqs. (5) and (6), allowing complex phases in coefficients. -/
structure Lists (D m q : ℕ) where
  /-- The Hamiltonian row. -/
  energy : Terms D q
  /-- The Hamiltonian must be self-adjoint. -/
  hermitian : energy.op.IsHermitian
  /-- The m jump rows. -/
  jumps : Fin m → Terms D q

theorem op_bound (u : Terms D q) : ‖u.op‖ ≤ coefficientMass u.coeff := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (l2_norm_unitary_le_one (u.unitary i))

namespace Lists

variable (L : Lists D m q)

/-- The exact Lindbladian specified by the unitary lists. -/
def spec : Spec D m := ⟨L.energy.op,L.hermitian,fun j => (L.jumps j).op⟩

/-- Hamiltonian coefficient sum c₀. -/
def h : ℝ := coefficientMass L.energy.coeff

/-- Jump coefficient sum cⱼ. -/
def c (j : Fin m) : ℝ := coefficientMass (L.jumps j).coeff

/-- Sum of the squared coefficient sums of the jump rows. -/
def v : ℝ := ∑ j, L.c j ^ 2

/-- Specification size of Eq. (7), with the phases absorbed. -/
def scale : ℝ := L.h + L.v

theorem h_nonneg : 0 ≤ L.h := coefficientMass_nonneg _

theorem c_nonneg (j : Fin m) : 0 ≤ L.c j := coefficientMass_nonneg _

theorem v_nonneg : 0 ≤ L.v := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem scale_nonneg : 0 ≤ L.scale := add_nonneg L.h_nonneg L.v_nonneg

/-- The second comparison of Eq. (32) holds for every unitary list. -/
theorem size_bound : L.spec.size ≤ L.scale := by
  refine add_le_add (op_bound L.energy) (Finset.sum_le_sum fun j _ => ?_)
  exact pow_le_pow_left₀ (norm_nonneg _) (op_bound (L.jumps j)) 2

/-- Corrected full comparison, with the factor two on the generator. -/
theorem comparison : finiteDiamondNorm L.spec.generator ≤
    ENNReal.ofReal (2*L.scale) :=
  L.spec.generator_diamond.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left L.size_bound zero_le_two))

end Lists

end Qatlib.Papers.LindbladSim16.MainResults.Decomposition
