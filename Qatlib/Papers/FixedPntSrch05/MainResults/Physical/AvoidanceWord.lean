/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.OppositeStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Query accounting for both sign choices in the avoidance recursion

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

/-- A forward or adjoint target instruction. -/
def token (I : Type) (b : Bool) : PreparedStep I :=
  if b then .dataForward else .dataBackward

/-- Replace the sign of just one inserted phase gate at every depth.
Inverse subwords are genuine adjoints including the prepared oracle. -/
def reversed (b : Bool) (s : I) : ℕ → List (PreparedStep I)
  | 0 => [.prepareForward]
  | n+1 =>
    let w := reversed b s n
    w ++ [.gate (shift b (outerProduct (Ket s)))] ++ inverseWord w ++ [token I (!b)] ++ w

/-- Counting both directions, the query budget is unchanged. -/
theorem counts (b : Bool) (s : I) (n : ℕ) :
    preparedDataQueries (reversed b s n) = queries n ∧
    preparedInputQueries (reversed b s n) = 2*queries n+1 ∧
    preparedFixedGates (reversed b s n) = queries n := by
  have htk : preparedDataQueries [token I (!b)] = 1 ∧
      preparedInputQueries [token I (!b)] = 0 ∧
      preparedFixedGates [token I (!b)] = 0 := by
    cases b <;> exact ⟨rfl,rfl,rfl⟩
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have h := inverseWord_counts (reversed b s n)
    simp only [reversed,data_append,input_append,gates_append,h.1,h.2.1,h.2.2,htk.1,
      htk.2.1,htk.2.2,ih.1,ih.2.1,ih.2.2,preparedDataQueries,preparedInputQueries,
      preparedFixedGates,queries_succ]
    omega

/-- Execute the program against the original positive phase oracle. -/
def circuit (b : Bool) (M : I → Bool) (U : Matrix I I ℂ) (s : I) (n : ℕ) :=
  evaluatePrepared (sourcePhaseShift (Projector (marked M))) U (reversed b s n)

/-- The first prepared matrix itself, at zero calls. -/
theorem base (b : Bool) (M : I → Bool) (U : Matrix I I ℂ) (s : I) :
    circuit b M U s 0 = U := by
  simp [circuit,reversed,evaluatePrepared,preparedInstruction]

/-- The counted recursion evaluates to precisely the opposite-phase step. -/
theorem next (b : Bool) (M : I → Bool) (U : Matrix I I ℂ) (s : I) (n : ℕ) :
    circuit b M U s (n+1) = reverseStep b M (circuit b M U s n) s := by
  cases b <;> simp [circuit,reversed,token,evaluatePrepared_append,evaluatePrepared,
    preparedInstruction,inverseWord_evaluate,reverseStep,shift,Matrix.mul_assoc]

end Phase

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
