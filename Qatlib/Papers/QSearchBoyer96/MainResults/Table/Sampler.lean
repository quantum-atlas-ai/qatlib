/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Table.Controlled
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Counted data-table execution of the Fourier sampler
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Table

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.SparseEvo.RowOracle

variable {I : Type} [Fintype I] [DecidableEq I] {b : ℕ}

open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend

/-- The source query word, with every controlled mark replaced by two
lookups and a single fixed, controlled comparison. T is not known. -/
def sampler (hN : 0 < N) (P : ℕ) (v : BitVec b) :=
  compile (compareValue v) (countedAECircuit P (QFTMatrix N) (⟨0,hN⟩ : Fin N))

/-- Start with the clock, control, address and b-bit value registers all zero. -/
def initial (hN : 0 < N) (hP : 2 ≤ P) : QState (Registers P (Fin N)) :=
  TensorState (Ket (⟨0,by omega⟩ : Fin P)) (TensorState (Ket false) (Ket ⟨0,hN⟩))

/-- The physical state of the lookup experiment. -/
def output (hN : 0 < N) (hP : 2 ≤ P) (T : Fin N → BitVec b) (v : BitVec b) :=
  Run (fetch (rows P T)) (sampler hN P v) (clean b (initial hN hP))

/-- Resource charges distinguish data reads from fixed comparison and preparation gates. -/
theorem sampler_counts (hN : 0 < N) (hP : 2 ≤ P) (v : BitVec b) :
    IsUnitaryCircuit (sampler hN P v) ∧
      QueryCount (sampler hN P v) = 2*(P-1) ∧
      GateCount (sampler hN P v) = 6*(P-1)+3 := by
  obtain ⟨hq,hg,hu⟩ := Adaptive.counted hN ∅ hP
  unfold sampler
  obtain ⟨h₁,h₂⟩ := counts (compareValue (P := P) (I := Fin N) v)
    (countedAECircuit P (QFTMatrix N) (⟨0,hN⟩ : Fin N))
  rw [h₁,h₂,hq,hg]
  exact ⟨unitary _ _ hu,rfl,by omega⟩

/-- Exact final state, including workspace cleanup for every history. -/
theorem output_eq (hN : 0 < N) (hP : 2 ≤ P) (T : Fin N → BitVec b) (v : BitVec b) :
    output hN hP T v = clean b (sourceCountingOutput N P hN hP (hits T v)) := by
  rw [output,sampler,run,controlled]
  rfl

/-- Reading the actual clock while ignoring the returned clean register
gives exactly the law used in both adaptive counting theorems. -/
theorem lookup_born (hN : 0 < N) (hP : 2 ≤ P)
    (T : Fin N → BitVec b) (v : BitVec b) (z : Fin P) :
    MeasureProb (output hN hP T v)
      (({p | p.1 = z} : Finset (Registers P (Fin N))) ×ˢ Finset.univ) =
        (Adaptive.law hN (hits T v) hP).prob z := by
  rw [output_eq,clean,measureProb_tensorState_left (normalized_ket _),Adaptive.born]

end Qatlib.Papers.QSearchBoyer96.MainResults.Table
