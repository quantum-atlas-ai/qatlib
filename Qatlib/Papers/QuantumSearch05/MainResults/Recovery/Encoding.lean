/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.BitGates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The six active and two unused binary basis labels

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

/-- High, middle and low wires, in decreasing order of significance. -/
abbrev Triple := (Bool × Bool) × Bool

/-- The three bits supplied as zeros before the fixed preparation. -/
def empty : Triple := ((false,false),false)

/-- Decode the first six binary labels and flag the unused pair. -/
def decode : Triple → Option (Fin 6)
  | ((false,false),false) => some 0
  | ((false,false),true) => some 1
  | ((false,true),false) => some 2
  | ((false,true),true) => some 3
  | ((true,false),false) => some 4
  | ((true,false),true) => some 5
  | ((true,true),_) => none

/-- Standard unsigned three-bit encoding of an element of the six-cycle. -/
def encode (b : Fin 6) : Triple :=
  ((decide (4 ≤ b.val), decide (b.val % 4 ≥ 2)), decide (b.val % 2 = 1))

/-- Each valid clock value is recovered from its binary representation. -/
theorem decode_encode (b : Fin 6) : decode (encode b) = some b := by
  fin_cases b <;> decide

/-- A valid binary label is recovered by encoding its decoded value. -/
theorem encode_decode {p : Triple} {b : Fin 6} (h : decode p = some b) : encode b = p := by
  have ht : ∀ (u : Triple) (k : Fin 6), decode u = some k → encode k = u := by decide
  exact ht p b h

/-- The two unused input states are fixed by the binary cycle. -/
def cycle : Equiv.Perm Triple where
  toFun p := match decode p with | none => p | some b => encode (b+1)
  invFun p := match decode p with | none => p | some b => encode (b-1)
  left_inv := by
    intro p
    cases h : decode p with
    | none => simp [h]
    | some b => simp [h,decode_encode,encode_decode h]
  right_inv := by
    intro p
    cases h : decode p with
    | none => simp [h]
    | some b => simp [h,decode_encode,encode_decode h]

/-- On the code subspace the operation is addition modulo six. -/
theorem cycle_apply (b : Fin 6) : cycle (encode b) = encode (b+1) := by
  simp [cycle,decode_encode]

/-- The two unused states are fixed points of the padded cycle. -/
theorem cycle_unused (b : Bool) : cycle ((true,true),b) = ((true,true),b) := rfl

/-- The Fourier state extended by zero on both unused binary labels. -/
def padded (p : Triple) : ℂ :=
  match decode p with
  | some b => clock b
  | none => 0

/-- The padded mode is still an eigenvector, including the unused sector. -/
theorem padded_back (p : Triple) : padded (cycle.symm p) = piThird*padded p := by
  cases h : decode p with
  | none => simp [cycle,h,padded]
  | some b => simp [cycle,h,padded,decode_encode,clock_back]

end Bits

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
