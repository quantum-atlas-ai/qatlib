/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Lemmas
public import Qatlib.Papers.LindbladSim16.MainResults.Corrections.Tuned
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact accepted column of the two-reflection amplifier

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


namespace Indication

/-- The repeated LCU circuit restricted to a specified preparation and projector. -/
structure Prepared (U : Matrix H H ℂ) (V Z : Matrix H I ℂ) (P : Matrix H H ℂ) : Prop where
  /-- A unitary dilation, including all ancillary registers. -/
  unitary : U ∈ Matrix.unitaryGroup _ ℂ
  /-- The initialized input frame. -/
  initial : IsIsometry V
  /-- The successful indicator event. -/
  test : IsOrthogonalProjector P
  /-- Success parameter one quarter, without any assumption on the norm of Z. -/
  half : P * (U * V) = (1/2 : ℂ) • Z

/-- All branches accepted by the actual indicator, before discarding any auxiliary qubits. -/
def picked (U : Matrix H H ℂ) (V : Matrix H I ℂ) (P : Matrix H H ℂ) :=
  P * (amplify U V P * V)

/-- The algebraic target column lies entirely in the accepting subspace. -/
theorem supported (h : Prepared U V Z P) : P * Z = Z := by
  have e := congrArg (fun X : Matrix H I ℂ => P * X) h.half
  change P * (P * (U * V)) = P * ((1/2 : ℂ) • Z) at e
  rw [←Matrix.mul_assoc,h.test.1,h.half,Matrix.mul_smul] at e
  exact (smul_right_injective _ (by norm_num : (1/2 : ℂ) ≠ 0)) e.symm

/-- The success vector has an explicit cubic correction for general targets. -/
theorem picked_eq (h : Prepared U V Z P) :
    picked U V P = Z + (1/2 : ℂ) • (Z * (1-Zᴴ*Z)) := by
  rw [picked,amplify_columns h.unitary h.initial h.test h.half,Matrix.mul_add,
    supported h,←Matrix.mul_assoc P,h.half,Matrix.smul_mul]

/-- For scalar target Gram c, the amplitude multiplier is (3−c)/2. -/
theorem picked_scalar (h : Prepared U V Z P) (hg : Zᴴ * Z = (c : ℂ) • (1 : Matrix I I ℂ)) :
    picked U V P = ((3-(c : ℂ))/2) • Z := by
  rw [picked_eq h,hg,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one]
  module

end Indication

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
