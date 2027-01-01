/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.ScalarWords
public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.AcceptanceLaw
public import Qatlib.Papers.LindbladSim16.MainResults.Readout.Project
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The actual measured indicator in a quarter-tuned one-qubit example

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
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Indication

/-- Born probability with the original labels and all retained workspace. -/
def measured (amplified : Bool) (t : ℝ) (n : ℕ) (X : Operator 2) : ℝ :=
  let R := scalarLists.rows t
  let z := zeroLabel 1 1
  let init := initial (none : Option (Fin 1)) z n
  let ok := success (J := Option (Fin 1)) z n
  let W := batch R none z n
  Readout.event (if amplified then full W init ok else W) init ok X

/-- The indicators before amplification accept with the true Kraus weight. -/
theorem measured_before {t : ℝ} (ht : 0 ≤ t) (hw : (scalarLists.rows t).weight ^ n ≤ 4)
    {X : Operator 2} (hx : IsDensityOperator X) :
    measured false t n X = (1+t^2)^n/4 :=
  before (scalar_prepared ht hw) (ideal_scalar ht n) X hx.2

/-- Equation (84) followed by an indicator check has a strictly quantifiable error. -/
theorem measured_after {t : ℝ} (ht : 0 ≤ t) (hw : (scalarLists.rows t).weight ^ n ≤ 4)
    {X : Operator 2} (hx : IsDensityOperator X) :
    1 - measured true t n X = ((1+t^2)^n-1)^2*(4-(1+t^2)^n)/4 :=
  missing (scalar_prepared ht hw) (ideal_scalar ht n) X hx.2

/-- One step at the exact parameter one quarter is a balanced indicator measurement
both before and after amplification, on every input state. -/
theorem half {X : Operator 2} (hx : IsDensityOperator X) :
    1/(scalarLists.rows 1).weight = 1/4 ∧ measured false 1 1 X = 1/2 ∧
      measured true 1 1 X = 1/2 := by
  have hw : (scalarLists.rows 1).weight = 4 := by
    rw [scalar_weight zero_le_one,Tuning.denominator]
    norm_num
  have hu : (scalarLists.rows 1).weight^1 ≤ 4 := by rw [hw,pow_one]
  have h := measured_after zero_le_one hu hx
  rw [hw,measured_before zero_le_one hu hx]
  norm_num at h ⊢
  linarith only [h]

end Indication

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
