/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Access.Translate
public import Qatlib.Papers.AmpEstBrass00.MainResults.Readout.Theorem13
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Single ordinary-oracle implementation of Count and its complement
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Access

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.WalkSearch.QuantumAccess
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open AePaddingOutputTransport
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Papers.AmpEstBrass00.MainResults.Readout

variable {N M k : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

/-- An M-evaluation word for arbitrary preparation, with no dependence
on the unknown Boolean function. -/
def program (neg : Bool) (M : ℕ) (A : Matrix I I ℂ) (j : I) :=
  translate neg (aePaddedAECircuit M A j)

/-- The fixed-gate cost counts each given Fourier or preparation gate
as one operation, exactly as for the original word. -/
def fixed (neg : Bool) (M : ℕ) := 5*(M-1)+3+(if neg then 3 else 2)*M

theorem program_cost (neg : Bool) (hM : 0 < M) (A : Matrix I I ℂ) (j : I) :
    QueryCount (program neg M A j) = M ∧
    GateCount (program neg M A j) = fixed neg M := by
  have hc := translate_cost neg (aePaddedAECircuit M A j)
  obtain ⟨hq,hg⟩ := padded_query_exact_M M hM A j
  rw [hq,hg] at hc
  exact hc

theorem program_valid (neg : Bool) (hM : 0 < M)
    (hA : A ∈ Matrix.unitaryGroup I ℂ) (j : I) :
    IsUnitaryCircuit (program neg M A j) := by
  apply translate_unitary
  rw [aePaddedAECircuit,isUnitaryCircuit_append]
  exact ⟨Readout.unitary hM hA j,by simp⟩

theorem program_output (neg : Bool) (hM : 0 < M) (A : Matrix I I ℂ)
    (j : I) (S : Finset I) :
    Run (bit M S) (program neg M A j) (input hM j) =
      state hM A j (select neg S) := by
  rw [program,run_translation,pad_same]

theorem program_law (neg : Bool) (hM : 0 < M)
    (hA : A ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I) (z : Fin M) :
    MeasureProb (Run (bit M S) (program neg M A j) (input hM j))
      (univ.filter (fun p => p.1=z)) = (law hM hA j (select neg S)).prob z := by
  rw [program_output]
  rfl

/-- Here and below the same bit oracle is used for Count(f) and
Count(¬f), including every repeated sample. -/
def word (hN : 0 < N) (neg : Bool) (M : ℕ) :=
  program neg M (QFTMatrix N) ⟨0,hN⟩

theorem word_cost (hN : 0 < N) (neg : Bool) (hM : 0 < M) :
    QueryCount (word hN neg M) = M ∧ GateCount (word hN neg M) = fixed neg M :=
  program_cost neg hM _ _

theorem word_valid (hN : 0 < N) (neg : Bool) (hM : 0 < M) :
    IsUnitaryCircuit (word hN neg M) :=
  program_valid neg hM (qftMatrix_unitary hN) ⟨0,hN⟩

def read (hN : 0 < N) (S : Finset (Fin N)) (neg : Bool) (hM : 0 < M) (z : Fin M) : ℝ :=
  MeasureProb (Run (bit M S) (word hN neg M) (input hM ⟨0,hN⟩))
    (univ.filter (fun p => p.1 = z))

theorem word_law (hN : 0 < N) (S : Finset (Fin N)) (neg : Bool) (hM : 0 < M)
    (z : Fin M) : read hN S neg hM z = (countLaw hN (select neg S) hM).prob z :=
  program_law neg hM (qftMatrix_unitary hN) ⟨0,hN⟩ S z

end Qatlib.Papers.AmpEstBrass00.MainResults.Access
