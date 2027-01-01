/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.KickInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Compilation of recursive words to actual modular queries

The reference is [Grover2005], [arXiv:quant-ph/0503205v1](https://arxiv.org/abs/quant-ph/0503205v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QuantumSearch05.MainResults.Recovery

open Matrix Finset
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open scoped Kronecker
variable {I : Type}

/-- Embed fixed gates alongside the clock. The data instructions
will access the modular oracle and its inverse. -/
def extendStep : PreparedStep I → PreparedStep (I × Fin 6)
  | .gate A => .gate (beside A)
  | .dataForward => .dataForward
  | .dataBackward => .dataBackward
  | .prepareForward => .prepareForward
  | .prepareBackward => .prepareBackward

/-- Compilation preserves all three counters. -/
theorem extend_counts (w : List (PreparedStep I)) :
    preparedDataQueries (w.map extendStep) = preparedDataQueries w ∧
    preparedInputQueries (w.map extendStep) = preparedInputQueries w ∧
    preparedFixedGates (w.map extendStep) = preparedFixedGates w := by
  induction w with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons c w ih =>
    cases c <;> simp [extendStep,preparedDataQueries,preparedInputQueries,
      preparedFixedGates,ih.1,ih.2.1,ih.2.2]

/-- Exact count after instantiating the modular oracle in the fixed-point recurrence. -/
theorem clock_counts [Fintype I] [DecidableEq I] (s : I) (m : ℕ) :
    let w := (fixedPointTargetWord s m).map extendStep
    preparedDataQueries w = queries m ∧ preparedInputQueries w = 2*queries m+1 ∧
      preparedFixedGates w = queries m := by
  dsimp only
  obtain ⟨ha,hb,hc⟩ := extend_counts (fixedPointTargetWord s m)
  rw [ha,hb,hc]
  exact fixed_point_target_word_counts s m

variable [DecidableEq I] [Fintype I]

/-- Intertwining for one gate, including both kinds of backward instructions. -/
theorem extend_instruction (S : Finset I) (U : Matrix I I ℂ) (v : QState I) (c : PreparedStep I) :
    preparedInstruction (sixOracle S) (beside U) (extendStep c) *ᵥ loaded v =
      loaded (preparedInstruction (sourcePhaseShift (Projector S)) U c *ᵥ v) := by
  cases c <;> simp only [extendStep,preparedInstruction,beside_adjoint,beside_action,
    kick,inverse_kick]

/-- A single reusable six-level register works for the full word. -/
theorem extend_execution (S : Finset I) (U : Matrix I I ℂ) (v : QState I)
    (w : List (PreparedStep I)) :
    evaluatePrepared (sixOracle S) (beside U) (w.map extendStep) *ᵥ loaded v =
      loaded (evaluatePrepared (sourcePhaseShift (Projector S)) U w *ᵥ v) := by
  induction w with
  | nil => simp [evaluatePrepared]
  | cons c w ih =>
    rw [List.map_cons,evaluatePrepared,evaluatePrepared,← Matrix.mulVec_mulVec,ih,
      extend_instruction,Matrix.mulVec_mulVec]

/-- Ordinary measurement on the data wires after tracing out the clock. -/
theorem clock_probability (n : ℕ) (S : Finset (Reg n)) (m : ℕ) :
    let s := ZeroStr n
    let w := (fixedPointTargetWord s m).map extendStep
    let v := evaluatePrepared (sixOracle S) (beside (HadamardN n)) w *ᵥ loaded (Ket s)
    (∑ x ∈ S, ∑ b, BornProb v (x,b)) =
      1-(1-(S.card:ℝ)/Fintype.card (Reg n))^(2*preparedDataQueries w+1) := by
  dsimp only
  rw [extend_execution,(extend_counts _).1]
  simp only [loaded_mass]
  exact hadamard_fixed_point_marked_probability n S m

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
