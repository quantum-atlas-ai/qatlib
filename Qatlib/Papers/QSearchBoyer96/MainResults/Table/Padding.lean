/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Table.Routing
public import Qatlib.Papers.QSearchBoyer96.MainResults.Table.Controlled
public import Qatlib.Papers.QSearchBoyer96.MainResults.Squares.Guarantee

@[expose] public section

/-!
# The padded square-count experiment still reads only the original table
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
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Squares

/-- Valid addresses keep their index. An unused padded address selects
address zero but the comparison is disabled on that whole branch. -/
def target (hN : 0 < N) (i : Fin (population N)) : Fin N :=
  if h : i.val < N then ⟨i.val,h⟩ else ⟨0,hN⟩

/-- No extra assumption on the value at address zero is needed. -/
theorem active (hN : 0 < N) (T : Fin N → BitVec b) (v : BitVec b)
    (i : Fin (population N)) :
    i ∈ pad (hits T v) ↔ i.val < N ∧ T (target hN i) = v := by
  by_cases hi : i.val < N
  · let j : Fin N := ⟨i.val,hi⟩
    have he : Fin.castLEEmb (larger N).le j = i := Fin.ext rfl
    have h := marked (hits T v) j
    rw [he,member] at h
    simpa [target,j,hi] using h
  · exact iff_of_false (unused _ i (not_lt.mp hi)) (fun h => hi h.1)

/-- Input-independent address and comparison for the padded sampler. -/
def toAddress (hN : 0 < N) (p : Registers P (Fin (population N))) :=
  target hN p.2.2

def allowed (N : ℕ) (v : BitVec b) (p : Registers P (Fin (population N))) (w : BitVec b) :=
  p.2.1 && decide (p.2.2.val < N ∧ w = v)

/-- The valid-address control implements the marker of exactly the padded
subset, for every table and every comparison target. -/
theorem padded_mark (hN : 0 < N) (T : Fin N → BitVec b) (v : BitVec b) (P : ℕ) :
    PhaseOracle (fun p : Registers P (Fin (population N)) =>
      allowed N v p ((T ∘ toAddress hN) p)) =
      aeControlledGate P (preparedMark (pad (hits T v))) := by
  rw [← controlled_phase]
  congr 1
  funext p
  unfold allowed
  refine congrArg (fun x => p.2.1 && x) ?_
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff,decide_eq_true_iff]
  exact (active hN T v p.2.2).symm

/-- Expand the padded clock experiment into a word with an extra clean
address register. The word is independent of the input T. -/
def paddedWord (hN : 0 < N) (P : ℕ) (v : BitVec b) :=
  routed (toAddress (P := P) hN) ⟨0,hN⟩
    (compile (allowed N v) (countedAECircuit P (QFTMatrix (population N))
      (⟨0,positive_size N⟩ : Fin (population N))))

end Qatlib.Papers.QSearchBoyer96.MainResults.Table
