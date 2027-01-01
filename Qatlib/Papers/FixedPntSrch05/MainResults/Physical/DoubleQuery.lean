/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.BinaryShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Compiling full prepared words for a one-bit XOR workspace

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}
open Qatlib.Papers.QuantumSearch05.MainResults
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
variable [Fintype I] [DecidableEq I] {U P : Matrix I I ℂ} {ψ : QState I}

namespace Phase

open LCUFixedPoint

omit [DecidableEq I] in
/-- A fixed operation does not touch the clean answer bit. -/
theorem lift_action (V : Matrix I I ℂ) (v : QState I) :
    LiftGate V *ᵥ blank v = blank (V *ᵥ v) := by
  rw [← ready_zero]
  change ApplyGate _ _ = _
  rw [applyGate_liftGate,ready_zero]
  rfl

/-- Compile either direction of a target phase using two ordinary XORs.
Each call to the preparation continues to act only on the data. -/
def expand : PreparedStep I → List (PreparedStep (I × Bool))
  | .gate A => [.gate (LiftGate A)]
  | .prepareForward => [.prepareForward]
  | .prepareBackward => [.prepareBackward]
  | .dataForward => [.dataForward,.gate (answer I true),.dataForward]
  | .dataBackward => [.dataForward,.gate (answer I false),.dataForward]

omit [Fintype I] in
/-- Target queries double, and there is one extra elementary phase for each
original target call, with the same number of preparation queries. -/
theorem expanded_counts (w : List (PreparedStep I)) :
    preparedDataQueries (w.flatMap expand) = 2*preparedDataQueries w ∧
    preparedInputQueries (w.flatMap expand) = preparedInputQueries w ∧
    preparedFixedGates (w.flatMap expand) = preparedFixedGates w + preparedDataQueries w := by
  induction w with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons c w ih =>
    rw [List.flatMap_cons,data_append,input_append,gates_append,ih.1,ih.2.1,ih.2.2]
    cases c <;> simp only [expand,preparedDataQueries,preparedInputQueries,preparedFixedGates] <;>
      omega

/-- The expanded instruction uncomputes every auxiliary amplitude after use. -/
theorem expanded (M : I → Bool) (U : Matrix I I ℂ) (v : QState I) (c : PreparedStep I) :
    evaluatePrepared (testGate M) (LiftGate U) (expand c) *ᵥ blank v =
      blank (preparedInstruction (sourcePhaseShift (Projector (marked M))) U c *ᵥ v) := by
  have he : (LiftGate U)ᴴ = LiftGate Uᴴ := by
    simp only [LiftGate,TensorGate,conjTranspose_kronecker,conjTranspose_one]
  cases c <;> simp only [expand,evaluatePrepared,preparedInstruction,Matrix.mul_one,
    he,lift_action,← Matrix.mul_assoc]
  · exact uncomputed M true v
  · exact uncomputed M false v

/-- Any prepared word, including its inverse gates, runs on a clean binary
answer workspace with the data output of the corresponding phase word. -/
theorem execute (M : I → Bool) (U : Matrix I I ℂ) (v : QState I) (w : List (PreparedStep I)) :
    evaluatePrepared (testGate M) (LiftGate U) (w.flatMap expand) *ᵥ blank v =
      blank (evaluatePrepared (sourcePhaseShift (Projector (marked M))) U w *ᵥ v) := by
  induction w with
  | nil => simp [evaluatePrepared]
  | cons c w ih =>
    rw [List.flatMap_cons,evaluatePrepared_append,evaluatePrepared,
      ← Matrix.mulVec_mulVec,ih,expanded,mulVec_mulVec]

end Phase

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
