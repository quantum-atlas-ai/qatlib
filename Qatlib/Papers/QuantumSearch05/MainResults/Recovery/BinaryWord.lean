/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.BinaryOracle
public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.ClockWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reusing the clean binary oracle inside an arbitrary prepared word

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
namespace Bits
variable {I : Type}

/-- A fixed data gate with three untouched work bits. -/
def withBits (V : Matrix I I ℂ) := V ⊗ₖ (1 : Matrix Triple Triple ℂ)

/-- A data-only operation does not change the three zero ancillas. -/
theorem data_blank [Fintype I] (V : Matrix I I ℂ) (v : QState I) :
    withBits V *ᵥ blank v = blank (V *ᵥ v) := by
  funext ⟨i,b⟩
  rw [mulVec,dotProduct,Fintype.sum_prod_type]
  simp only [withBits,mulVec,dotProduct,kroneckerMap_apply,blank,Matrix.one_apply,mul_ite,
    mul_one,mul_zero,ite_mul,zero_mul,sum_ite_eq,ite_eq_left (Finset.mem_univ _),sum_mul,
    mul_assoc]

/-- Fixed gates act on the data. Preparation and its inverse are data-only.
The query slots are implemented by the clean oracle or its inverse. -/
def binaryStep : PreparedStep I → PreparedStep (I × Triple)
  | .gate A => .gate (withBits A)
  | .dataForward => .dataForward
  | .dataBackward => .dataBackward
  | .prepareForward => .prepareForward
  | .prepareBackward => .prepareBackward

/-- All three query counters survive the encoding. -/
theorem binary_counts (w : List (PreparedStep I)) :
    preparedDataQueries (w.map binaryStep) = preparedDataQueries w ∧
    preparedInputQueries (w.map binaryStep) = preparedInputQueries w ∧
    preparedFixedGates (w.map binaryStep) = preparedFixedGates w := by
  induction w with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons c w ih =>
    cases c <;> simp [binaryStep,preparedDataQueries,preparedInputQueries,
      preparedFixedGates,ih.1,ih.2.1,ih.2.2]

variable [DecidableEq I] [Fintype I]

/-- Each compiled instruction acts exactly on an input with three zero work bits. -/
theorem instruction (S : Finset I) (U : Matrix I I ℂ) (v : QState I) (c : PreparedStep I) :
    preparedInstruction (cleanOracle S) (withBits U) (binaryStep c) *ᵥ blank v =
      blank (preparedInstruction (sourcePhaseShift (Projector S)) U c *ᵥ v) := by
  have he : (withBits U)ᴴ = withBits Uᴴ := by
    rw [withBits,conjTranspose_kronecker,conjTranspose_one,withBits]
  cases c <;> simp only [binaryStep,preparedInstruction,he,data_blank,clean_action,clean_inverse]

/-- The workspace is zero after every complete instruction, including inverse calls. -/
theorem execute (S : Finset I) (U : Matrix I I ℂ) (v : QState I)
    (w : List (PreparedStep I)) :
    evaluatePrepared (cleanOracle S) (withBits U) (w.map binaryStep) *ᵥ blank v =
      blank (evaluatePrepared (sourcePhaseShift (Projector S)) U w *ᵥ v) := by
  induction w with
  | nil => simp [evaluatePrepared]
  | cons c w ih =>
    rw [List.map_cons,evaluatePrepared,evaluatePrepared,← Matrix.mulVec_mulVec,ih,
      instruction,Matrix.mulVec_mulVec]

/-- In particular, starting from an ordinary basis state and three zeros
executes the recursive iterate and returns the three zeros. -/
theorem recursive (S : Finset I) (U : Matrix I I ℂ) (s : I) (m : ℕ) :
    let w := (fixedPointTargetWord s m).map binaryStep
    preparedDataQueries w = queries m ∧ preparedInputQueries w = 2*queries m+1 ∧
    evaluatePrepared (cleanOracle S) (withBits U) w *ᵥ blank (Ket s) =
      blank (iterate U (Projector S) s m *ᵥ Ket s) := by
  dsimp only
  obtain ⟨ha,hb,_⟩ := binary_counts (fixedPointTargetWord s m)
  rw [ha,hb,execute,fixed_point_target_word_evaluate]
  exact ⟨(fixed_point_target_word_counts s m).1,(fixed_point_target_word_counts s m).2.1,rfl⟩

end Bits

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
