/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.IdleBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The actual prepare-select-unprepare row for scalar input lists

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Corrections
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
variable {U P : Matrix H H ℂ} {V Y Z : Matrix H I ℂ} {c : ℝ} {n : ℕ}
variable {D : ℕ} {A B : Type} {F G : Gate A D}


namespace Indication

variable [Fintype A] [DecidableEq A]

omit [Fintype A] in
/-- A selected phase on a control label multiplies its data block by a scalar. -/
theorem idle_select (D : ℕ) (c : A → ℂ) : Idle (select (phaseAbsorbed c
    (fun _ => (1 : Operator D)))) := by
  intro a b
  refine ⟨if a = b then coefficientPhase (c a) else 0,?_⟩
  ext i j
  by_cases h : a = b <;> simp [select,entry,phaseAbsorbed,h]

/-- The inverse preparation is essential on the output side. -/
theorem idle_lcu (D : ℕ) (c : A → ℂ) (z : A) :
    Idle (coefficientLCUUnitary c (fun _ => (1 : Operator D)) z) :=
  ((idle_tensor D (coefficientPrepare c z)).adjoint.mul
    (idle_select D c)).mul (idle_tensor D (coefficientPrepare c z))

/-- Every selected Pauli word for the test list is the identity. -/
theorem table (t : ℝ) (j : Option (Fin 1)) :
    (scalarLists.rows t).gate j = fun _ => (1 : Operator 2) := by
  funext a
  rcases j with _ | j <;> rcases a with _ | k | ⟨b,u,v⟩ <;>
    simp [Lists.rows,Lists.gate,scalarLists,identityTerm]

/-- The zero-mass row and the active row are both scalar in each block. -/
theorem idle_row (t : ℝ) (z : Label 1 1) (j : Option (Fin 1)) :
    Idle ((scalarLists.rows t).row z j) := by
  rw [Rows.row,table]
  split
  · exact idle_lcu _ _ _
  · exact idle_one _ _

/-- Only the initialized column is needed for the repeated row circuit. -/
def BlankIdle (F : Gate A D) (z : A) := ∀ a, ∃ c : ℂ, entry F a z = c • (1 : Operator D)

/-- Every outcome of the one-step experiment leaves the data untouched. -/
theorem blank_row (t : ℝ) :
    BlankIdle ((scalarLists.rows t).circuit none (zeroLabel 1 1)) (none,zeroLabel 1 1) := by
  rintro ⟨j,a⟩
  obtain ⟨b,h⟩ := idle_row t (zeroLabel 1 1) j a (zeroLabel 1 1)
  refine ⟨((scalarLists.rows t).mu j : ℂ) * b,?_⟩
  have h' (x y : Fin 2) := congrFun (congrFun h x) y
  ext x y
  simp only [entry,Rows.circuit_entry,Matrix.smul_apply,smul_eq_mul]
  rw [mul_assoc]
  exact congrArg (fun w => ((scalarLists.rows t).mu j : ℂ) * w) (h' x y)

end Indication

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
