/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Mirror.Product

@[expose] public section

/-!
# The two control basis changes on page 20

False selects the indicator-only reflection P₀. True selects the joint
reflection P₁ and includes the purifier preparation inside the conjugation.
Both use precisely the conditional coefficient preparations of the rows.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Mirror

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {n m g : ℕ} {W : Type} [Fintype W]

open Qatlib.Papers.LindbladSim16.MainResults.GateBound hiding width
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Circuit

open Qatlib.Papers.LindbladSim16.MainResults.Truncation

variable {r h : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Preparation
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement

variable {K : Type} [Fintype K] [DecidableEq K]

abbrev Purifier (n : ℕ) := Option (Fin (width n))

abbrev Indicator (n : ℕ) := Label (width n) 1

def unit (n : ℕ) := bypass (width n) 1

/-- Indicator preparation multiplexer. -/
def prepare (f : Table n) (r : ℕ) (j : Purifier n) :
    Matrix (Indicator n) (Indicator n) ℂ :=
  let R := (data f).rows (step r)
  if 0 < R.mass j then coefficientPrepare (R.coeff j) (zeroLabel _ _) else 1

theorem prepare_unitary (f : Table n) (r : ℕ) (j : Purifier n) :
    prepare f r j ∈ Matrix.unitaryGroup _ ℂ := by
  dsimp only [prepare]
  split
  next h => exact coefficientPrepare_unitary _ _ h
  next => exact one_mem _

/-- Only the rank-one test P₁ includes the purifier preparation. -/
def purify (b : Bool) (f : Table n) (r : ℕ) :
    Matrix (Purifier n) (Purifier n) ℂ :=
  if b then nonnegativePrepare ((data f).rows (step r)).mu none else 1

theorem purify_unitary (b : Bool) (f : Table n) (r : ℕ) :
    purify b f r ∈ Matrix.unitaryGroup _ ℂ := by
  cases b
  · exact one_mem _
  · let R := (data f).rows (step r)
    exact nonnegativePrepare_unitary _ _ R.mu_nonneg (R.mu_sq
      ((data f).weight_pos (step_nonneg r)))

/-- Change of basis for the selected reflection. -/
def load (b : Bool) (f : Table n) (r : ℕ) : Matrix (Letter n) (Letter n) ℂ :=
  select (prepare f r) *
    (purify b f r ⊗ₖ (1 : Matrix (Indicator n) (Indicator n) ℂ))

theorem load_unitary (b : Bool) (f : Table n) (r : ℕ) :
    load b f r ∈ Matrix.unitaryGroup _ ℂ :=
  mul_mem (select_unitary _ (prepare_unitary _ _))
    (Matrix.kronecker_mem_unitary (purify_unitary _ _ _) (one_mem _))

theorem load_entry (b : Bool) (f : Table n) (r : ℕ) (x y : Letter n) :
    load b f r x y = purify b f r x.1 y.1 * prepare f r x.1 x.2 y.2 := by
  rw [load,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single x.1]
  · simp [select,Matrix.one_apply,mul_comm]
  · intro j _ hj
    simp [select,Ne.symm hj]
  · simp

theorem loaded (f : Table n) (r : ℕ) (x : Letter n) :
    load true f r x (unit n) =
      before ((data f).rows (step r)) none (zeroLabel _ _) x := by
  rw [load_entry]
  rfl

/-- In the indicator-only basis change the purifier sectors are invariant. -/
theorem unchanged (f : Table n) (r : ℕ) (x y : Letter n) (h : x.1 ≠ y.1) :
    load false f r x y = 0 := by
  rw [load_entry,purify]
  simp [h]

end Qatlib.Papers.LindbladSim16.MainResults.Mirror
