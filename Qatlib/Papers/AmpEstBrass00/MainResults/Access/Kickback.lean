/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Readout.Theorem12
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Computing the controlled marking phase with one evaluation of f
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

abbrev Wires (M : ℕ) (I : Type) := Fin M × Bool × I

/-- The grid is a spectator. A query flips the Boolean answer wire
exactly at the good inputs, including when that wire is superposed. -/
def answer (M : ℕ) (S : Finset I) (p : Wires M I) : Wires M I :=
  (p.1,if p.2.2 ∈ S then !p.2.1 else p.2.1,p.2.2)

omit [Fintype I] in
theorem twice (M : ℕ) (S : Finset I) : Function.Involutive (answer M S) := by
  rintro ⟨z,b,i⟩
  by_cases hi : i ∈ S <;> simp [answer,hi]

def bit (M : ℕ) (S : Finset I) := permMatrix (answer M S)

theorem bit_unitary (M : ℕ) (S : Finset I) : bit M S ∈ Matrix.unitaryGroup (Wires M I) ℂ :=
  permMatrix_unitary (twice M S)

def changeBasis (M : ℕ) (I : Type) [Fintype I] [DecidableEq I] :=
  TensorGate (1 : Matrix (Fin M) (Fin M) ℂ) (TensorGate Hadamard (1 : Matrix I I ℂ))

theorem change_unitary (M : ℕ) :
    changeBasis M I ∈ Matrix.unitaryGroup (Wires M I) ℂ :=
  tensorGate_unitary (by simp) (tensorGate_unitary hadamard_unitary (by simp))

theorem change_apply (ψ : QState (Wires M I)) (z : Fin M) (b : Bool) (i : I) :
    ApplyGate (changeBasis M I) ψ (z,b,i) =
      Hadamard b false * ψ (z,false,i) + Hadamard b true * ψ (z,true,i) := by
  simp [ApplyGate,changeBasis,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    TensorGate,Matrix.one_apply,add_comm]

theorem controlled_mark (S : Finset I) (ψ : QState (Wires M I))
    (z : Fin M) (b : Bool) (i : I) :
    ApplyGate (aeControlledGate M (preparedMark S)) ψ (z,b,i) =
      if b = true ∧ i ∈ S then -ψ (z,b,i) else ψ (z,b,i) := by
  rw [aeControlledGate,phaseControlledOracle_apply]
  cases b
  · simp [applyGate_one]
  · have hp (x : QState I) : ApplyGate (preparedMark S) x = x - (2:ℂ) • Collapse x S := by
      simp only [ApplyGate,preparedMark,Matrix.sub_mulVec,Matrix.one_mulVec,
        Matrix.smul_mulVec,Collapse]
    by_cases hi : i ∈ S <;> simp [hp,collapse_apply,hi]
    ring

/-- Two Hadamards on the answer wire turn exactly one ordinary query
into the controlled sign used inside every counted amplification step. -/
theorem kickback (S : Finset I) (ψ : QState (Wires M I)) :
    ApplyGate (changeBasis M I)
      (ApplyGate (bit M S) (ApplyGate (changeBasis M I) ψ)) =
      ApplyGate (aeControlledGate M (preparedMark S)) ψ := by
  funext p
  rcases p with ⟨z,b,i⟩
  rw [controlled_mark,change_apply,bit,applyGate_permMatrix (twice M S),
    applyGate_permMatrix (twice M S)]
  have hs : ((sqrt 2:ℂ)⁻¹)^2 = 1/2 := by rw [inv_pow,sqrt2_sq,one_div]
  by_cases hi : i ∈ S <;> cases b <;>
    simp [answer,hi,change_apply,Hadamard] <;>
    ring_nf <;> rw [hs] <;> ring

theorem complement (S : Finset I) (ψ : QState (Wires M I)) :
    ApplyGate (bit M univ) (ApplyGate (bit M S) ψ) = ApplyGate (bit M Sᶜ) ψ := by
  funext p
  rcases p with ⟨z,b,i⟩
  rw [bit,applyGate_permMatrix (twice M _),bit,applyGate_permMatrix (twice M _),
    bit,applyGate_permMatrix (twice M _)]
  by_cases hi : i ∈ S <;> simp [answer,hi]

end Qatlib.Papers.AmpEstBrass00.MainResults.Access
