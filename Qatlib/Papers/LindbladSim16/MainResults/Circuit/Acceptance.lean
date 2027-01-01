/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Fresh
public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.ReflectionLaws

@[expose] public section

/-!
# Projecting a circuit onto its accepted indicators

The register order is auxiliary followed by the data. A diagonal
projector selects entire data blocks, including all purifier labels.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Circuit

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

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {A B J : Type}

open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

variable [Fintype A] [DecidableEq A]

/-- Accept a full ancillary label independently of the system index. -/
def indicator (D : ℕ) (ok : A → Bool) : Gate A D :=
  Matrix.diagonal fun p => if ok p.1 then (1:ℂ) else 0

omit [DecidableEq I] [Fintype I] in
theorem indicator_mul (ok : A → Bool) (X : Matrix (A × Fin D) I ℂ)
    (p : A × Fin D) (j : I) :
    (indicator D ok * X) p j = if ok p.1 then X p j else 0 := by
  rw [indicator,Matrix.diagonal_mul]
  split <;> simp

theorem indicator_projector (D : ℕ) (ok : A → Bool) :
    IsOrthogonalProjector (indicator D ok) := by
  constructor
  · ext p q
    rw [indicator_mul]
    by_cases h : ok p.1 = true
    · simp [h]
    · simp [indicator,Matrix.diagonal_apply,h]
  · ext p q
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
    by_cases h : p = q
    · subst q
      simp [indicator]
    · simp [indicator,h,Ne.symm h]

theorem indicator_columns (ok : A → Bool) (U : Gate A D) (z : A) :
    indicator D ok * (U * encodingFiber (I := Fin D) z) =
      columns (branch U z ok) := by
  ext ⟨a,i⟩ j
  rw [indicator_mul,fiber_action]
  cases h : ok a <;> simp [columns,branch,h,entry]

/-- Matrix compression of all successful branches into one joint column. -/
theorem indicator_scaled (ok : A → Bool) (U : Gate A D) (z : A)
    {K : A → Operator D} {c : ℂ} (he : ∀ a, branch U z ok a = c • K a) :
    indicator D ok * (U * encodingFiber (I := Fin D) z) = c • columns K := by
  rw [indicator_columns]
  ext ⟨a,i⟩ j
  simp only [columns,he,Matrix.smul_apply]

end Qatlib.Papers.LindbladSim16.MainResults.Circuit
