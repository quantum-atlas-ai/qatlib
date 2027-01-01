/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Decomposition.Lists
public import Qatlib.Concepts.Linear.Access.BlockEncoding.EncodingCore.PrepareUnitary

@[expose] public section

/-!
# A family of linear combinations, including zero rows

The preparation weights are the row masses divided by the Euclidean
norm of the entire mass vector. A zero row has zero preparation weight.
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

/-- One linear combination of unitary matrices per Kraus label. -/
structure Rows (D : ℕ) (J A : Type) where
  /-- Complex coefficients after placing any scalar phases in them. -/
  coeff : J → A → ℂ
  /-- The selected system gates. -/
  gate : J → A → Operator D
  /-- Every branch, including all zero-weight padding, is unitary. -/
  unitary : ∀ j a, gate j a ∈ Matrix.unitaryGroup _ ℂ

namespace Rows

variable {J A : Type} [Fintype J] [Fintype A] (R : Rows D J A)

/-- The Kraus matrix of one row. -/
def op (j : J) : Operator D := ∑ a, R.coeff j a • R.gate j a

/-- The row coefficient norm sⱼ. -/
def mass (j : J) : ℝ := coefficientMass (R.coeff j)

/-- Reciprocal of the success parameter from Eq. (58). -/
def weight : ℝ := ∑ j, R.mass j ^ 2

/-- The positive square root of the total squared coefficient mass. -/
def root : ℝ := Real.sqrt R.weight

/-- Real amplitudes of the purifier register. -/
def mu (j : J) : ℝ := R.mass j / R.root

omit [Fintype J] in
theorem mass_nonneg (j : J) : 0 ≤ R.mass j := coefficientMass_nonneg _

theorem weight_nonneg : 0 ≤ R.weight := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem root_sq : R.root ^ 2 = R.weight := Real.sq_sqrt R.weight_nonneg

theorem mu_nonneg (j : J) : 0 ≤ R.mu j :=
  div_nonneg (R.mass_nonneg j) (Real.sqrt_nonneg _)

theorem mu_sq (h : 0 < R.weight) : ∑ j, R.mu j ^ 2 = 1 := by
  simp only [mu,div_pow,← Finset.sum_div,R.root_sq]
  exact div_self h.ne'

omit [Fintype J] in
theorem zero_row (j : J) (h : R.mass j = 0) : R.op j = 0 := by
  simp [op,(coefficientMass_eq_zero_iff _).mp h]

end Rows

end Qatlib.Papers.LindbladSim16.MainResults.Decomposition
