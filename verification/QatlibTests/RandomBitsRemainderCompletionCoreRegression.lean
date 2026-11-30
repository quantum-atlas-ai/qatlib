/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.AdversaryBounds.AdvDuality.NativeWeightedSampling

@[expose] public section


namespace QatlibTests.RandomBitsRemainderCompletionCoreRegression
open Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive
open Qatlib.Concepts.AdversaryBounds.AdvDuality.RandomBitsNativeDefs
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridCounts
open Qatlib.Concepts.AdversaryBounds.AdvDuality.RaceOutcome

/-! Strict consumer for the native unary-race sampling law.

This file actually calls the interface built by
`QAtlaslib.Foundations.Execution.NativeWeightedSampling`: it consumes
the hitting law, the non-termination statement,
the encoded instruction ledger and the peak footprint of the *same* native
program `UnaryRace.program`.

It imports only the implementation module: it does not import the aggregate
anchor, so the aggregate closure really loads this file.
-/
set_option autoImplicit false

namespace Tests.RandomBitsRemainderCompletionRegression

open Qatlib.Foundations.PureStateMath
open scoped ENNReal

/-! ### The hitting law on concrete weights -/

/-- Unequal weights `(1, 2)`: the `out0` symbol is written with probability
`2/3` and the `out1` symbol with probability `1/3`. -/
example : leftMass 1 2 = ENNReal.ofReal ((2 : ℝ) / 3) ∧
    rightMass 1 2 = ENNReal.ofReal ((1 : ℝ) / 3) := by
  have h := (clause23_complete 1 2).1 (by omega)
  rw [h.1, h.2]
  norm_num

/-- Equal weights `(1, 1)`: the two written outcomes are equiprobable. -/
example : leftMass 1 1 = ENNReal.ofReal ((1 : ℝ) / 2) ∧
    rightMass 1 1 = ENNReal.ofReal ((1 : ℝ) / 2) := by
  have h := (clause23_complete 1 1).1 (by omega)
  rw [h.1, h.2]
  norm_num

/-- A zero left weight forces the right endpoint: the `out1` symbol is written
with probability one. -/
example : leftMass 0 3 = 1 ∧ rightMass 0 3 = 0 := by
  have h := (clause23_complete 0 3).1 (by omega)
  rw [h.1, h.2]
  norm_num

/-- A zero right weight forces the left endpoint: the `out0` symbol is written
with probability one. -/
example : leftMass 3 0 = 0 ∧ rightMass 3 0 = 1 := by
  have h := (clause23_complete 3 0).1 (by omega)
  rw [h.1, h.2]
  norm_num

/-- The zero-total-weight encoding writes no output symbol at all. -/
example : leftMass 0 0 = 0 ∧ rightMass 0 0 = 0 := by
  have h := (clause23_complete 0 0).2 (by omega)
  rw [h.1, h.2]
  norm_num

/-! ### The law is stated for every pair of positive weights -/

example (a b : ℕ) (h : 0 < a + b) :
    leftMass a b = ENNReal.ofReal ((b : ℝ) / (a + b : ℝ)) ∧
      rightMass a b = ENNReal.ofReal ((a : ℝ) / (a + b : ℝ)) :=
  (clause23_complete a b).1 h

example (a b : ℕ) (h : 0 < a + b) :
    leftMass a b + rightMass a b = 1 :=
  leftMass_add_rightMass a b h

/-! ### The timeout bias -/

/-- A finite native budget never over-reports the unbounded outcome mass of the
same program. -/
example (n a b : ℕ) : leftEvent n a b ≤ leftMass a b :=
  leftEvent_le_leftMass n a b

/-! ### The never atom is empty and the ledger is the real one -/

/-- The native race always terminates with one of the two written outputs. -/
example (a b : ℕ) (h : 0 < a + b) : raceNeverMass a b = 0 :=
  (clause24_complete a b h).1

/-- The total halted mass of the unbounded native law is one. -/
example (a b : ℕ) (h : 0 < a + b) :
    (∑' r, NativeTape.haltedMass Qatlib.Concepts.AdversaryBounds.AdvDuality.RandomBitsNativeDefs.program (Qatlib.Concepts.AdversaryBounds.AdvDuality.RandomBitsNativeDefs.loaded a b) r) = 1 :=
  (clause24_complete a b h).2

/-- The instruction ledger of the encoded race is the loader prefix plus the
fair-bit suffix plus the one paid output write.  For the concrete weights
`(2, 3)` and one fresh bit the loader costs three instructions and the walk
one. -/
example : (NativeTape.run Qatlib.Concepts.AdversaryBounds.AdvDuality.RandomBitsNativeDefs.program (2+1+1) [true] (Qatlib.Concepts.AdversaryBounds.AdvDuality.RandomBitsNativeDefs.input 2 3)).steps = 4 := by
  have h := encoded_ledger 2 3 1 (by omega) (by omega) [true]
  have hb : (NativeTape.run Qatlib.Concepts.AdversaryBounds.AdvDuality.RandomBitsNativeDefs.program (2+1+1) [true]
      (Qatlib.Concepts.AdversaryBounds.AdvDuality.RandomBitsNativeDefs.input 2 3)).bits.length = 1 := by rfl
  have ho : (Qatlib.Concepts.AdversaryBounds.AdvDuality.RandomBitsNativeDefs.walk 1 [true] 2 3).out = Option.none := by rfl
  rw [h, hb, ho]
  norm_num

/-- The peak loaded-cell footprint of the race is the unary cell count. -/
example : (Qatlib.Concepts.AdversaryBounds.AdvDuality.RandomBitsNativeDefs.workspace 2 3
    (NativeTape.run Qatlib.Concepts.AdversaryBounds.AdvDuality.RandomBitsNativeDefs.program 1 [] (Qatlib.Concepts.AdversaryBounds.AdvDuality.RandomBitsNativeDefs.loaded 2 3)).trace).card = 6 := by
  rw [loaded_workspace 1 2 3 []]

#print axioms clause23_complete
#print axioms clause24_complete
#print axioms encoded_ledger

end Tests.RandomBitsRemainderCompletionRegression

end QatlibTests.RandomBitsRemainderCompletionCoreRegression
