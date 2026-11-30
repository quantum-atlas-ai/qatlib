/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
public import Qatlib.Concepts.AdaptiveCP.BranchTrace.StoppingJointDefs
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit
public import Qatlib.Concepts.BlockEncoding.Basic
public import QatlibTests.RandomBitsRemainderCompletionCoreRegression
public import Qatlib.Concepts.MixedInstrument.ClockBridge.WeightedSampler
public import Qatlib.Concepts.MixedInstrument.ClockBridge.RandomBits
public import Qatlib.Concepts.ShadowModels.FairBitRecords.RandomBitsDefs

@[expose] public section

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BlockEncoding
open QatlibTests.RandomBitsRemainderCompletionCoreRegression.Tests.RandomBitsRemainderCompletionRegression
open QatlibTests.RandomBitsRemainderCompletionCoreRegression
open Qatlib.Concepts.CompressedQuery.CompressOracle Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace
open Qatlib.Concepts.StoppingCore.InterruptBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdversaryBounds.AdvDuality.FairFeedback
open Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridCounts
open Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridLeaf
open Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridProgram
open Qatlib.Concepts.ShadowModels.FairBitRecords Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Concepts.MixedInstrument.ClockBridge

/-! Strict consumer for the *cost* law of the native unary race of
`Foundations-RANDOM-BITS` (`G23`/`G24`, continued).

This file actually calls the interface built by
`Qatlib.Concepts.MixedInstrument.ClockBridge.WeightedSampler`: it consumes the
scheduled statements `g23_complete` and `Qatlib.Concepts.MixedInstrument.ClockBridge.g24_complete`, i.e. the expected
fair-bit cost, the explicit tail bound, the strict pending-event recursion, the
loader binding and the finite-truncation budget of the *same* Frozen native
program `Qatlib.ExecutionRemainderCompletion.UnaryRace.program`.

The concrete instances below are the ones used by the callers of the paid
sampler: unequal weights `(3, 5)`, the equiprobable pair `(1, 1)`, a zero
weight, the zero-total-weight encoding, and a truncation at the requested
failure probability `1/100`.

It imports only implementation modules: it does not import the aggregate
anchor, so the aggregate closure really loads this file.
-/
set_option autoImplicit false

namespace Tests.RandomBitsRemainderCompletionRegression

open scoped ENNReal

/-! ### The expected cost of the same race -/

/-- Unequal weights `(3, 5)`: the race reads `15` fair bits on average, and
the loaded program spends `16` native instructions on average (the fair-bit
walk plus the single paid output write). -/
example : expectedBits 3 5 = (15 : ℝ≥0∞) ∧ expectedSteps 3 5 = (16 : ℝ≥0∞) := by
  have h := Qatlib.Concepts.MixedInstrument.ClockBridge.clause23_complete
  have hbits := h.expectedBits_eq 3 5
  have hsteps := h.expectedSteps_eq 3 5 (by omega)
  rw [hbits, hsteps]
  norm_num

/-- The equiprobable pair `(1, 1)`: the race reads a single fair bit on
average and spends two native instructions on average. -/
example : expectedBits 1 1 = (1 : ℝ≥0∞) ∧ expectedSteps 1 1 = (2 : ℝ≥0∞) := by
  have h := Qatlib.Concepts.MixedInstrument.ClockBridge.clause23_complete
  have hbits := h.expectedBits_eq 1 1
  have hsteps := h.expectedSteps_eq 1 1 (by omega)
  rw [hbits, hsteps]
  norm_num

/-- A zero weight never reads a fair bit: the race is over before it starts. -/
example : expectedBits 0 7 = (0 : ℝ≥0∞) ∧ expectedBits 7 0 = (0 : ℝ≥0∞) := by
  have h := Qatlib.Concepts.MixedInstrument.ClockBridge.clause23_complete
  have h1 := h.expectedBits_eq 0 7
  have h2 := h.expectedBits_eq 7 0
  rw [h1, h2]
  norm_num

/-- The zero-total-weight encoding never reads a fair bit either: it halts
without writing any output. -/
example : expectedBits 0 0 = (0 : ℝ≥0∞) := by
  have h := Qatlib.Concepts.MixedInstrument.ClockBridge.clause23_complete
  have h1 := h.expectedBits_eq 0 0
  rw [h1]
  norm_num

/-! ### The explicit tail of the same race -/

/-- The explicit tail bound for the weights `(3, 5)`: after `100` fair-bit
reads the race is still pending with probability at most
`15 · (1 - 1/64)¹⁰⁰`. -/
example : pendingProb 101 3 5 ≤ (15 : ℝ) * (1 - 1 / 64) ^ 100 := by
  have h := Qatlib.Concepts.MixedInstrument.ClockBridge.clause23_complete
  have htail := h.tail_bound 100 3 5 (by omega)
  have hdec : decayReal 3 5 = 1 - 1 / 64 := by
    simp only [decayReal]
    norm_num [show (3 + 5 : ℕ) = 8 by omega]
  have hmul : (Nat.cast 3 : ℝ) * (Nat.cast 5 : ℝ) = 15 := by norm_num
  have htail' : pendingProb 101 3 5 ≤ (15 : ℝ) * (1 - 1 / 64) ^ 100 := by
    have h2 := htail
    rw [show (100 + 1) = 101 by omega] at h2
    rw [hdec, hmul] at h2
    exact h2
  exact htail'

/-! ### The strict pending event of the same race -/

/-- The pending event of the same program splits evenly over the two
neighbours: for the weights `(3, 5)` the pending mass after two instructions is
the average of the pending masses of the two neighbour races. -/
example : pendingMass 2 3 5 =
    (1 / 2 : ℝ≥0∞) * pendingMass 1 2 6 + (1 / 2 : ℝ≥0∞) * pendingMass 1 4 4 := by
  have h := Qatlib.Concepts.MixedInstrument.ClockBridge.clause24_complete
  have hrec := h.succ 1 3 5 (by omega) (by omega)
  rw [show (1 + 1) = 2 by omega] at hrec
  rwa [show (3 - 1 : ℕ) = 2 by omega, show (5 + 1 : ℕ) = 6 by omega,
    show (3 + 1 : ℕ) = 4 by omega, show (5 - 1 : ℕ) = 4 by omega] at hrec

/-- After one instruction the race with weights `(3, 5)` is still pending with
probability one: neither neighbour race has halted yet. -/
example : pendingMass 1 3 5 = 1 := by
  have h := Qatlib.Concepts.MixedInstrument.ClockBridge.clause24_complete
  have hrec := h.succ 0 3 5 (by omega) (by omega)
  have hzb1 := h.zero_budget 2 6 (by omega)
  have hzb2 := h.zero_budget 4 4 (by omega)
  rw [show (0 + 1) = 1 by omega] at hrec
  rw [hrec]
  norm_num [hzb1, hzb2]
  exact ENNReal.inv_two_add_inv_two

/-- A race that starts at an endpoint is never pending after the first
instruction, and the zero-total-weight encoding is never pending at all. -/
example : pendingMass 7 0 5 = 0 ∧ pendingMass 7 0 0 = 0 := by
  have h := Qatlib.Concepts.MixedInstrument.ClockBridge.clause24_complete
  have h1 := h.left_endpoint 6 0 5 (by omega)
  have h2 := h.degenerate 7
  rw [h1, h2]
  norm_num

/-! ### The loader of the serialized input -/

/-- The actual program started from the serialized unary input shares its
pending event with the loaded race once the deterministic loader has run: for
the weights `(3, 5)` the pending mass after `9` instructions of the actual
program is the pending mass of the loaded race after `5` instructions. -/
example : pendingInputMass (3 + 1 + 5) 3 5 = pendingMass 5 3 5 := by
  have h := Qatlib.Concepts.MixedInstrument.ClockBridge.clause24_complete
  have htr := h.loader 5 3 5 (by omega) (by omega)
  exact htr

/-! ### The finite truncation of the same program -/

/-- The truncation of the same program at the requested failure probability
`1/100` uses the explicit budget `(3+5)² · ⌈15/(1/100)⌉ = 96000`
instructions of the race, and the pending mass of the same program at that
budget is at most `1/100`. -/
example : truncationBudget 3 5 (1 / 100 : ℝ) = 96000 ∧
    pendingProb 96001 3 5 ≤ (1 / 100 : ℝ) := by
  have h := Qatlib.Concepts.MixedInstrument.ClockBridge.clause24_complete
  have htr := h.truncation 3 5 (by omega) (1 / 100 : ℝ) (by norm_num)
  have hbud : truncationBudget 3 5 (1 / 100 : ℝ) = 96000 := by
    simp only [truncationBudget]
    norm_num [Nat.ceil_ofNat]
  constructor
  · exact hbud
  · have h2 := htr
    rw [hbud] at h2
    exact h2

/-! ### The actual program started from the serialized input -/

/-- The actual program started from the serialized unary input for the weights
`(3, 5)` spends `20` native instructions on average: the `4` loader
instructions, the `15` fair-bit reads of the race and the single paid output
write. -/
example : expectedInputSteps 3 5 = (20 : ℝ≥0∞) := by
  have h := expectedInputSteps_eq 3 5 (by omega) (by omega)
  rw [h]
  norm_num

/-- While the deterministic loader of the actual program runs, the program is
still pending: at the loader budget `4` and one budget earlier the pending
mass of the actual program is one. -/
example : pendingInputMass 4 3 5 = 1 ∧ pendingInputMass 3 3 5 = 1 := by
  have h1 := pendingInputMass_one 4 3 5 (by omega) (by omega) (by omega)
  have h2 := pendingInputMass_one 3 3 5 (by omega) (by omega) (by omega)
  rw [h1, h2]
  norm_num

/-- The actual program started from the serialized input shares the tail of the
loaded race: after the loader and `100` fair-bit reads the pending mass of the
actual program is at most `15 · (1 - 1/64)¹⁰⁰`. -/
example : pendingInputMass (3 + 1 + 100 + 1) 3 5 ≤
    ENNReal.ofReal (15 : ℝ) * (ENNReal.ofReal (1 - 1 / 64 : ℝ)) ^ 100 := by
  have h := pendingInputMass_tail 100 3 5 (by omega) (by omega) (by omega)
  have hdec : decayReal 3 5 = 1 - 1 / 64 := by
    simp only [decayReal]
    norm_num [show (3 + 5 : ℕ) = 8 by omega]
  have hmul : (Nat.cast 3 : ℝ) * (Nat.cast 5 : ℝ) = 15 := by norm_num
  rw [hdec, hmul] at h
  exact h

/-- The real pending mass of the actual program is the pending mass of the
loaded race once the loader has run, and the explicit geometric tail of the
loaded race is therefore also the tail of the actual program. -/
example : pendingInputProb (3 + 1 + 100 + 1) 3 5 ≤ (15 : ℝ) * (1 - 1 / 64) ^ 100 := by
  have h := Qatlib.Concepts.MixedInstrument.ClockBridge.clause23_complete.tail_bound 100 3 5 (by omega)
  have h2 := pendingInputProb_eq 101 3 5 (by omega) (by omega)
  rw [h2]
  have hdec : decayReal 3 5 = 1 - 1 / 64 := by
    simp only [decayReal]
    norm_num [show (3 + 5 : ℕ) = 8 by omega]
  have hmul : (Nat.cast 3 : ℝ) * (Nat.cast 5 : ℝ) = 15 := by norm_num
  rw [hdec, hmul] at h
  exact h

/-- The finite truncation of the *actual* program started from the serialized
input charges the loader to the budget: the budget is `4 + 96000 = 96004`
native instructions, and the pending mass of the actual program at that
budget is at most the requested failure probability `1/100`. -/
example : truncationBudgetInput 3 5 (1 / 100 : ℝ) = 96004 ∧
    pendingInputProb (truncationBudgetInput 3 5 (1 / 100) + 1) 3 5 ≤ (1 / 100 : ℝ) := by
  have htr := pendingInputProb_truncation 3 5 (by omega) (by omega) (by omega) (1 / 100 : ℝ)
    (by norm_num)
  have hbud : truncationBudgetInput 3 5 (1 / 100 : ℝ) = 96004 := by
    simp only [truncationBudgetInput]
    norm_num [truncationBudget, Nat.ceil_ofNat]
  constructor
  · exact hbud
  · rw [hbud] at htr
    rw [hbud]
    exact htr

/-! ### The outcome partition and the truncation bias of the same program -/

/-- The law of the same program splits into the two written outcomes and the
pending event: for the weights `(3, 5)` at the native budget `100` the three
masses sum to one. -/
example : Qatlib.Concepts.AdversaryBounds.AdvDuality.leftEvent 100 3 5 + Qatlib.Concepts.AdversaryBounds.AdvDuality.rightEvent 100 3 5
    + pendingMass 100 3 5 = 1 := by
  have h := Qatlib.Concepts.MixedInstrument.ClockBridge.clause24_complete
  exact h.partition 100 3 5 (by omega)

/-- The same partition at a race that starts at the left endpoint: the program
has already written its output, so the left mass is one, the right mass is
zero, and nothing is pending. -/
example : Qatlib.Concepts.AdversaryBounds.AdvDuality.leftEvent 7 0 5 + Qatlib.Concepts.AdversaryBounds.AdvDuality.rightEvent 7 0 5
    + pendingMass 7 0 5 = 1 := by
  have h := Qatlib.Concepts.MixedInstrument.ClockBridge.clause24_complete
  have hp := h.partition 7 0 5 (by omega)
  have hleft : Qatlib.Concepts.AdversaryBounds.AdvDuality.leftEvent 7 0 5 = 1 :=
    Qatlib.Concepts.AdversaryBounds.AdvDuality.leftEvent_zero_left 7 5 (by omega) (by omega)
  have hright : Qatlib.Concepts.AdversaryBounds.AdvDuality.rightEvent 7 0 5 = 0 :=
    Qatlib.Concepts.AdversaryBounds.AdvDuality.rightEvent_zero_left 7 5 (by omega) (by omega)
  have hpend : pendingMass 7 0 5 = 0 := pendingMass_left_endpoint 7 5 (by omega)
  rw [hleft, hright, hpend] at hp
  rw [hleft, hright, hpend]
  exact hp

/-- The truncation bias of the same program: the truncated left mass differs
from the true left mass `5/8`, scaled by the mass that did return an answer, by
at most the failure probability of the truncation. -/
example : |leftEventProb 100 3 5 - (1 - pendingProb 100 3 5) * ((5 : ℝ) / 8)|
    ≤ pendingProb 100 3 5 := by
  have h := Qatlib.Concepts.MixedInstrument.ClockBridge.clause24_complete
  have hb := h.bias_left 100 3 5 (by omega)
  have hconv : ((5 : ℝ) / 8) = ((Nat.cast 5 : ℝ) / (Nat.cast 3 + Nat.cast 5)) := by norm_num
  rw [hconv]
  exact hb

/-- The same bias on the right outcome, against the true right mass `3/8`. -/
example : |rightEventProb 100 3 5 - (1 - pendingProb 100 3 5) * ((3 : ℝ) / 8)|
    ≤ pendingProb 100 3 5 := by
  have h := Qatlib.Concepts.MixedInstrument.ClockBridge.clause24_complete
  have hb := h.bias_right 100 3 5 (by omega)
  have hconv : ((3 : ℝ) / 8) = ((Nat.cast 3 : ℝ) / (Nat.cast 3 + Nat.cast 5)) := by norm_num
  rw [hconv]
  exact hb

/-- The same bias at the left endpoint, where the numbers are exact: the
truncated law is the true law, so the distortion is zero. -/
example : |leftEventProb 7 0 5 - (1 - pendingProb 7 0 5) * ((5 : ℝ) / 5)|
    ≤ pendingProb 7 0 5 := by
  have h := Qatlib.Concepts.MixedInstrument.ClockBridge.clause24_complete
  have hb := h.bias_left 7 0 5 (by omega)
  have hleft : leftEventProb 7 0 5 = 1 := by
    show (Qatlib.Concepts.AdversaryBounds.AdvDuality.leftEvent 7 0 5).toReal = 1
    rw [Qatlib.Concepts.AdversaryBounds.AdvDuality.leftEvent_zero_left 7 5 (by omega) (by omega)]
    norm_num
  have hpend : pendingProb 7 0 5 = 0 := by
    show (pendingMass 7 0 5).toReal = 0
    rw [pendingMass_left_endpoint 7 5 (by omega)]
    norm_num
  rw [hleft, hpend] at hb
  rw [hleft, hpend]
  norm_num

/-! ### The multi-bucket sampler built from the same native race -/

/-- The multi-bucket sampler built from the *same* Frozen native unary race:
for the bucket weights `(1, 2, 3)` the three bucket masses are exactly
`1/6`, `2/6` and `3/6`, the composed sampler has no never atom, it reads `10`
fair bits on average and spends `49/3` native instructions on average. -/
example :
    leafMass (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) [true] = (1 : ℝ) / 6 ∧
    leafMass (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) [false, true] = (2 : ℝ) / 6 ∧
    leafMass (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) [false, false] = (3 : ℝ) / 6 ∧
    massSum (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) = 1 ∧
    treeBits (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) = 10 ∧
    treeSteps (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) = (49 : ℝ) / 3 := by
  have h := clause23_multibucket
  set t : BucketTree := BucketTree.node (BucketTree.leaf 1)
    (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3)) with ht
  have hpos : PositiveTree t := by
    simp [PositiveTree, ht]
  have h1 := h.leaf_mass t [true] hpos (by simp [isPath, ht])
  have h2 := h.leaf_mass t [false, true] hpos (by simp [isPath, ht])
  have h3 := h.leaf_mass t [false, false] hpos (by simp [isPath, ht])
  have h4 := h.mass_sum t hpos
  have hw : (leafWeight t [true] : ℝ) = 1 := by
    simp [leafWeight, ht]
  have hw2 : (leafWeight t [false, true] : ℝ) = 2 := by
    simp [leafWeight, ht]
  have hw3 : (leafWeight t [false, false] : ℝ) = 3 := by
    simp [leafWeight, ht]
  have htot : (totalWeight t : ℝ) = 6 := by
    simp [totalWeight, ht]
  constructor
  · rw [h1, hw, htot]
  constructor
  · rw [h2, hw2, htot]
  constructor
  · rw [h3, hw3, htot]
  constructor
  · exact h4
  constructor
  · norm_num [treeBits, totalWeight, ht]
  · norm_num [treeSteps, totalWeight, ht]

/-! ### The finite truncation of the composed multi-bucket sampler -/

/-- The node instance of the composed multi-bucket sampler runs the **same**
Frozen native program: for the root node of the bucket tree `(1, 2, 3)` the two
subtree weights are `1` and `5`, and the law of that node instance is the law
of the loaded race of the same program — the deterministic loader prefix only
shifts the budget. -/
example : (nodeLaw 100 1 5).toLeft = rightEventProb 100 1 5 ∧
    (nodeLaw 100 1 5).toRight = leftEventProb 100 1 5 ∧
    (nodeLaw 100 1 5).pending = pendingProb 100 1 5 := by
  exact nodeLaw_eq_loaded 100 1 5 (by omega) (by omega)

/-- The composed multi-bucket sampler of the bucket weights `(1, 2, 3)` at the
native race budget `100`: the truncated mass of every bucket is at most its true
mass `1/6`, `2/6` and `3/6`, and the composed sampler reaches a bucket with
probability at most one. -/
example : treeLeafMassTrunc 100 (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) [true] ≤ (1 : ℝ) / 6 ∧
    treeLeafMassTrunc 100 (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) [false, true] ≤ (2 : ℝ) / 6 ∧
    treeLeafMassTrunc 100 (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) [false, false] ≤ (3 : ℝ) / 6 ∧
    treeSuccessProb 100 (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) ≤ 1 ∧
    0 ≤ treePendingProb 100 (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) := by
  have hpos : PositiveTree (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) := by
    simp [PositiveTree]
  have h := clause23_multibucket
  have h1 := h.leaf_mass (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) [true] hpos (by simp [isPath])
  have h2 := h.leaf_mass (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) [false, true] hpos (by simp [isPath])
  have h3 := h.leaf_mass (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) [false, false] hpos
    (by simp [isPath])
  have t1 := treeLeafMassTrunc_le 100 (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) [true] (by simp [isPath]) hpos
  have t2 := treeLeafMassTrunc_le 100 (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) [false, true] (by simp [isPath]) hpos
  have t3 := treeLeafMassTrunc_le 100 (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) [false, false] (by simp [isPath]) hpos
  have hw1 : (leafWeight (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) [true] : ℝ) = 1 := by
    simp [leafWeight]
  have hw2 : (leafWeight (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) [false, true] : ℝ) = 2 := by
    simp [leafWeight]
  have hw3 : (leafWeight (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) [false, false] : ℝ) = 3 := by
    simp [leafWeight]
  have htot : (totalWeight (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) : ℝ) = 6 := by
    simp [totalWeight]
  have hs := treeSuccessProb_le_one 100 (BucketTree.node (BucketTree.leaf 1)
    (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) hpos
  have hp := treePendingProb_nonneg 100 (BucketTree.node (BucketTree.leaf 1)
    (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) hpos
  rw [h1, hw1, htot] at t1
  rw [h2, hw2, htot] at t2
  rw [h3, hw3, htot] at t3
  exact ⟨t1, t2, t3, hs, hp⟩

/-- The truncation bias of the composed multi-bucket sampler: the truncated
mass of the bucket `2/6` differs from its true mass, scaled by the mass that
did return an answer, by at most the failure probability of the composed
truncation. -/
example : |treeLeafMassTrunc 100 (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) [false, true] -
      (1 - treePendingProb 100 (BucketTree.node (BucketTree.leaf 1)
        (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3)))) *
        leafMass (BucketTree.node (BucketTree.leaf 1)
          (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) [false, true]|
      ≤ treePendingProb 100 (BucketTree.node (BucketTree.leaf 1)
        (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) := by
  have hpos : PositiveTree (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) := by
    simp [PositiveTree]
  have h := Qatlib.Concepts.MixedInstrument.ClockBridge.clause24_complete
  exact h.tree_bias 100 (BucketTree.node (BucketTree.leaf 1)
    (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) [false, true] hpos (by simp [isPath])

/-- The mass that the finite budget of the composed sampler removes from a
bucket is at most the failure probability of the composed sampler. -/
example : leafMass (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) [true] -
      treeLeafMassTrunc 100 (BucketTree.node (BucketTree.leaf 1)
        (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) [true]
      ≤ treePendingProb 100 (BucketTree.node (BucketTree.leaf 1)
        (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) := by
  have hpos : PositiveTree (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) := by
    simp [PositiveTree]
  exact treeDeficit_le 100 (BucketTree.node (BucketTree.leaf 1)
    (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) [true] (by simp [isPath]) hpos

/-- The failure probability of the composed truncation is at most the
node-by-node account: the reach mass of the root node times the failure
probability of the race instance at that node, plus the two subtrees. -/
example : treePendingProb 100 (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) ≤
    treePendingByNodes 100 (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) 1 := by
  have hpos : PositiveTree (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) := by
    simp [PositiveTree]
  have h := Qatlib.Concepts.MixedInstrument.ClockBridge.clause24_complete
  exact h.tree_nodes 100 (BucketTree.node (BucketTree.leaf 1)
    (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) hpos

/-- The failure probability of the composed sampler splits at the root into the
pending event of the root node instance and the two branches of that instance
weighted by the failure probabilities of the two subtrees. -/
example : treePendingProb 100 (BucketTree.node (BucketTree.leaf 1)
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))) =
    (nodeLaw 100 1 5).pending +
    (nodeLaw 100 1 5).toLeft * treePendingProb 100 (BucketTree.leaf 1) +
    (nodeLaw 100 1 5).toRight * treePendingProb 100
      (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3)) := by
  have h := Qatlib.Concepts.MixedInstrument.ClockBridge.clause24_complete
  exact h.tree_succ 100 (BucketTree.leaf 1)
    (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3)) (by simp [PositiveTree])

/-! ### The reliable evaluation of real weights -/

/-- The reliable evaluation of the real weights `(1/3, 2/3)` at the scale
`1000`: the finitely encoded cell counts are `333` and `666`, the law of the
same native race on those counts is exactly `2/3`, and the certified error of
that evaluation is at most one cell over the `999` encoded cells. -/
example : encWeight 1000 (1 / 3 : ℝ) = 333 ∧ encWeight 1000 (2 / 3 : ℝ) = 666 ∧
    |Qatlib.Concepts.AdversaryBounds.AdvDuality.leftProb (encWeight 1000 (1 / 3 : ℝ))
        (encWeight 1000 (2 / 3 : ℝ)) - (2 / 3 : ℝ)|
      ≤ 1 / 999 := by
  have hA : encWeight 1000 (1 / 3 : ℝ) = 333 := by
    simp only [encWeight]
    norm_num
  have hB : encWeight 1000 (2 / 3 : ℝ) = 666 := by
    simp only [encWeight]
    norm_num
  have herr := Qatlib.Concepts.MixedInstrument.ClockBridge.clause23_complete.encoding_error 1000 (1 / 3 : ℝ) (2 / 3 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by omega)
  rw [hA, hB] at herr
  refine ⟨hA, hB, ?_⟩
  rw [hA, hB]
  simpa using herr

/-- The machine fee of that reliable evaluation: the same race on the encoded
counts `333` and `666` reads `221778` fair bits on average, which is below the
`250000 = 1000²/4` fair bits of the scale bound. -/
example : (expectedBits (encWeight 1000 (1 / 3 : ℝ)) (encWeight 1000 (2 / 3 : ℝ))).toReal
      = 221778 ∧
    (expectedBits (encWeight 1000 (1 / 3 : ℝ)) (encWeight 1000 (2 / 3 : ℝ))).toReal
      ≤ 250000 := by
  have hA : encWeight 1000 (1 / 3 : ℝ) = 333 := by
    simp only [encWeight]
    norm_num
  have hB : encWeight 1000 (2 / 3 : ℝ) = 666 := by
    simp only [encWeight]
    norm_num
  have hbits := encExpectedBits 1000 (1 / 3 : ℝ) (2 / 3 : ℝ)
  have hcost := Qatlib.Concepts.MixedInstrument.ClockBridge.clause23_complete.encoding_cost 1000 (1 / 3 : ℝ) (2 / 3 : ℝ)
    (by norm_num) (by norm_num) (by norm_num)
  rw [hA, hB] at hbits hcost
  rw [hA, hB, hbits, ENNReal.toReal_mul]
  norm_num

/-- The two-sided budget of the same program on the real input `(1/3, 2/3)`:
the truncated law of the encoded race differs from the real law `2/3` by at
most the encoding error `1/999` plus the failure probability of the finite
truncation itself. -/
example : |leftEventProb 100 (encWeight 1000 (1 / 3 : ℝ)) (encWeight 1000 (2 / 3 : ℝ))
        - (2 / 3 : ℝ)|
      ≤ 1 / 999 + pendingProb 100 (encWeight 1000 (1 / 3 : ℝ))
        (encWeight 1000 (2 / 3 : ℝ)) := by
  have hA : encWeight 1000 (1 / 3 : ℝ) = 333 := by
    simp only [encWeight]
    norm_num
  have hB : encWeight 1000 (2 / 3 : ℝ) = 666 := by
    simp only [encWeight]
    norm_num
  have h := Qatlib.Concepts.MixedInstrument.ClockBridge.clause24_complete.encoding_truncation 1000 (1 / 3 : ℝ) (2 / 3 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by omega) 100
  rw [hA, hB] at h
  rw [hA, hB]
  simpa using h

/-! ### The state-dependent composed sampler -/

/-- The two-state sampler used by the state-dependent consumers: the state
selects the weight of each of the two buckets, while the structure of the
sampler stays the same in every state. -/
def twoStateTree : StateBucketTree (Fin 2) :=
  StateBucketTree.node (StateBucketTree.leaf (fun s => if s = 0 then 1 else 3))
    (StateBucketTree.leaf (fun s => if s = 0 then 3 else 1))

/-- The state-dependent multi-bucket law of the **same** Frozen native race:
in state `0` the two buckets weigh `(1, 3)` and in state `1` they weigh `(3, 1)`,
so the bucket masses are `1/4` and `3/4` in the first state and `3/4` and `1/4`
in the second one. -/
example : stateLeafMass twoStateTree 0 [true] = (1 : ℝ) / 4 ∧
    stateLeafMass twoStateTree 0 [false] = (3 : ℝ) / 4 ∧
    stateLeafMass twoStateTree 1 [true] = (3 : ℝ) / 4 ∧
    stateLeafMass twoStateTree 1 [false] = (1 : ℝ) / 4 := by
  have h := clause23_state_selection
  have hpos0 : PositiveStateTree twoStateTree 0 := by
    simp [PositiveStateTree, twoStateTree]
  have hpos1 : PositiveStateTree twoStateTree 1 := by
    simp [PositiveStateTree, twoStateTree]
  have h1 := h.state_leaf_mass (Fin 2) twoStateTree 0 [true] hpos0
    (by simp [stateIsPath, twoStateTree])
  have h2 := h.state_leaf_mass (Fin 2) twoStateTree 0 [false] hpos0
    (by simp [stateIsPath, twoStateTree])
  have h3 := h.state_leaf_mass (Fin 2) twoStateTree 1 [true] hpos1
    (by simp [stateIsPath, twoStateTree])
  have h4 := h.state_leaf_mass (Fin 2) twoStateTree 1 [false] hpos1
    (by simp [stateIsPath, twoStateTree])
  rw [h1, h2, h3, h4]
  simp [stateLeafWeight, stateTotalWeight, twoStateTree]

/-- The machine fee of the same native race in the two states of a two-state
machine: the race runs with the weights `(3, 5)` in state `0` and with the
weights `(5, 3)` in state `1`, and reads `15` fair bits on average in both
states. -/
example : expectedBits 3 5 = (15 : ℝ≥0∞) ∧ expectedBits 5 3 = (15 : ℝ≥0∞) := by
  have h := clause23_state_selection
  have h1 := h.state_cost (Fin 2) (fun _ : Fin 2 => 3) (fun _ : Fin 2 => 5) 0
  have h2 := h.state_cost (Fin 2) (fun _ : Fin 2 => 5) (fun _ : Fin 2 => 3) 1
  rw [h1, h2]
  norm_num

/-- The explicit tail of the same race in a state: with the weights `(3, 5)` of
the first state the pending mass after `100` fair-bit reads is at most
`15 · (1 - 1/64)¹⁰⁰`. -/
example : pendingProb 101 3 5 ≤ (15 : ℝ) * (1 - 1 / 64) ^ 100 := by
  have h := clause23_state_selection
  have htail := h.state_tail (Fin 2) (fun _ : Fin 2 => 3) (fun _ : Fin 2 => 5) 0 100 (by norm_num)
  have hdec : decayReal 3 5 = 1 - 1 / 64 := by
    simp only [decayReal]
    norm_num [show (3 + 5 : ℕ) = 8 by omega]
  have hmul : (Nat.cast 3 : ℝ) * (Nat.cast 5 : ℝ) = 15 := by norm_num
  rw [hdec, hmul] at htail
  exact htail

/-! ### The relative truncation bias and the binary-weight cost -/

/-- The relative truncation bias of the same program: the truncated law,
conditioned on having returned an answer, differs from the true law `5/8` by
at most the failure probability divided by the mass that did return an
answer. -/
example : |leftEventProb 200 3 5 / (1 - pendingProb 200 3 5) - ((5 : ℝ) / 8)|
    ≤ pendingProb 200 3 5 / (1 - pendingProb 200 3 5) := by
  have hlt : pendingProb 200 3 5 < 1 := by
    have h := Qatlib.Concepts.MixedInstrument.ClockBridge.clause23_complete.tail_bound 199 3 5 (by omega)
    have hdec : decayReal 3 5 = 1 - 1 / 64 := by
      simp only [decayReal]
      norm_num [show (3 + 5 : ℕ) = 8 by omega]
    have hmul : (Nat.cast 3 : ℝ) * (Nat.cast 5 : ℝ) = 15 := by norm_num
    rw [hdec, hmul] at h
    norm_num at h
    linarith
  have h := truncation_bias_relative 200 3 5 (by omega) hlt
  have hconv : ((5 : ℝ) / 8) = ((Nat.cast 5 : ℝ) / (Nat.cast 3 + Nat.cast 5)) := by norm_num
  rw [hconv]
  exact h

/-- The fair-bit cost of the same native race for the binary weight `2^10`:
`1024` fair-bit reads and `1025` native instructions on average, while the
unary input of those two weights has `1026` cells.  The cost of this backend
is of the order of the unary input length, not of the bit length of the
weights. -/
example : expectedBits (2 ^ 10) 1 = (1024 : ℝ≥0∞) ∧
    expectedSteps (2 ^ 10) 1 = (1025 : ℝ≥0∞) ∧
    (Qatlib.Concepts.AdversaryBounds.AdvDuality.encodedInput (2 ^ 10) 1).length = 1026 := by
  have h := binaryWeight_cost 10
  constructor
  · rw [h.1]
    norm_num
  constructor
  · rw [h.2.1]
    norm_num
  · rw [h.2.2]
    norm_num

/-! ### The two kinds of state-dependent selection of the same native race -/

/-- The two kinds of state-dependent selection of the same native race, for
the weights `(3, 5)`: the state selects the weights of the program (the left
outcome of the same program then has mass `5/8`), and the state selects the
label direction of the physical output symbol (in state `true` the label
`true` is the left outcome and carries `5/8`, in state `false` it is the right
outcome and carries `3/8`). -/
example : Qatlib.Concepts.AdversaryBounds.AdvDuality.leftProb 3 5 = (Nat.cast 5 : ℝ) / (Nat.cast 3 + Nat.cast 5) ∧
    Qatlib.Concepts.AdversaryBounds.AdvDuality.rightProb 3 5 = (Nat.cast 3 : ℝ) / (Nat.cast 3 + Nat.cast 5) ∧
    stateLabelMass 3 5 true = (Nat.cast 5 : ℝ) / (Nat.cast 3 + Nat.cast 5) ∧
    stateLabelMass 3 5 false = (Nat.cast 3 : ℝ) / (Nat.cast 3 + Nat.cast 5) := by
  have h := clause23_state_selection
  have h1 := h.weighted (Fin 1) (fun _ => 3) (fun _ => 5) 0 (by norm_num)
  have h2 := h.label_true 3 5 (by omega)
  have h3 := h.label_false 3 5 (by omega)
  have h4 := Qatlib.Concepts.AdversaryBounds.AdvDuality.rightProb_eq 3 5 (by omega)
  rw [h1, h2, h3, h4]
  simp

/-! ### The explicit budget of the composed multi-bucket sampler -/

/-- The three-bucket tree used by the budget consumers: the buckets carry the
encoded weights `1`, `2` and `3`, so the tree has two internal nodes and the
total encoded weight `6`. -/
def threeBucketTree : BucketTree :=
  BucketTree.node (BucketTree.leaf 1) (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))

/-- The composed multi-bucket sampler on the tree `(1, (2, 3))`: the composed
budget for the requested failure probability `1/100` is the explicit `36001`
native instructions of the largest node instance, and at that budget the
composed sampler returns **no** bucket with probability at most `1/100`. -/
example : treeTruncationBudget threeBucketTree (1 / 100 : ℝ) = 36001 ∧
    treePendingProb (treeTruncationBudget threeBucketTree (1 / 100 : ℝ)) threeBucketTree
      ≤ 1 / 100 := by
  have hpos : PositiveTree threeBucketTree := by
    simp [PositiveTree, threeBucketTree]
  have hbudget : treeTruncationBudget threeBucketTree (1 / 100 : ℝ) = 36001 := by
    norm_num [treeTruncationBudget, treeTruncationBudgetWith, nodeBudget, truncationBudget,
      treeInternalCount, totalWeight, threeBucketTree]
  have h := Qatlib.Concepts.MixedInstrument.ClockBridge.clause24_complete.tree_budget threeBucketTree (1 / 100 : ℝ) hpos (by norm_num)
  refine ⟨hbudget, ?_⟩
  simpa [hbudget] using h

/-- Each node instance of the composed sampler is charged its own share of the
allowed failure probability: the node of the subtree `(2, 3)` runs the **same**
Frozen native race with the explicit budget `30001` native instructions and
fails with probability at most `1/200`, the share of `1/100` that the two
internal nodes of the tree are allowed together. -/
example : nodeBudget 2 (1 / 100 : ℝ) 2 3 = 30001 ∧
    (nodeLaw 30001 2 3).pending ≤ 1 / 200 := by
  have hpos : PositiveTree (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3)) := by
    simp [PositiveTree]
  have hcov := treeTruncationBudgetWith_covers 2 (1 / 100 : ℝ)
    (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))
  have hbound := nodePendingBound_of_covers 2 (1 / 100 : ℝ) (by norm_num) (by norm_num)
    (treeTruncationBudgetWith 2 (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))
      (1 / 100 : ℝ))
    (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3)) hpos hcov
  have hbudget : treeTruncationBudgetWith 2 (BucketTree.node (BucketTree.leaf 2) (BucketTree.leaf 3))
      (1 / 100 : ℝ) = 30001 := by
    norm_num [treeTruncationBudgetWith, nodeBudget, truncationBudget, totalWeight]
  refine ⟨?_, ?_⟩
  · norm_num [nodeBudget, truncationBudget]
  · rw [← hbudget]
    have h := hbound.1
    norm_num [totalWeight] at h
    exact h

/-- The **worst-case** budget of the composed sampler on the tree `(1, (2, 3))`:
at the composed budget `36001` a single run of the composed sampler executes at
most `72007` native instructions, and that worst case is a real run of the
composed sampler: the path `[false, false]` costs exactly `72007`. -/
example : treeWorstSteps 36001 threeBucketTree = 72007 ∧
    treePathCost 36001 threeBucketTree [false, false] = 72007 := by
  norm_num [treeWorstSteps, treePathCost, totalWeight, threeBucketTree]

/-- The worst case of the composed sampler is bounded by the depth of the tree
times the cost of the most expensive node instance: the tree `(1, (2, 3))` has
depth `2` and total encoded weight `6`, so a run of the composed sampler at the
composed budget `36001` costs at most `2 · (6 + 1 + 36001) = 72016` native
instructions. -/
example : treeDepth threeBucketTree = 2 ∧
    (treeDepth threeBucketTree : ℝ) * ((totalWeight threeBucketTree : ℝ) + 1 + 36001) = 72016 ∧
    treeWorstSteps 36001 threeBucketTree ≤ 72016 := by
  have h := Qatlib.Concepts.MixedInstrument.ClockBridge.clause23_complete.tree_worst 36001 threeBucketTree
  have hdepth : treeDepth threeBucketTree = 2 := by
    norm_num [treeDepth, threeBucketTree]
  have hweight : (totalWeight threeBucketTree : ℝ) = 6 := by
    norm_num [totalWeight, threeBucketTree]
  have hw : treeWorstSteps 36001 threeBucketTree = 72007 := by
    norm_num [treeWorstSteps, totalWeight, threeBucketTree]
  refine ⟨hdepth, ?_, ?_⟩
  · rw [hdepth, hweight]
    norm_num
  · rw [hw]
    have h' := h
    norm_num [hdepth, hweight] at h'
    linarith

/-! ### The expected budget of the truncated composed multi-bucket sampler -/

/-- The finite truncation of the *actual* program of the same Frozen native
race wastes at most the budget times the failure probability: the program with
the weights `(3, 5)`, truncated at the native budget `100`, costs at most its
untruncated expectation `20` instructions plus `100` times the probability of
not halting in time, and that probability is the pending mass of the loaded
race at the budget `97`. -/
example : truncatedInputSteps 100 3 5 ≤ (20 : ℝ≥0∞) + ((100 : ℕ) : ℝ≥0∞) *
      pendingInputMass 100 3 5 ∧
    pendingInputMass 100 3 5 = pendingMass 96 3 5 := by
  have h := Qatlib.Concepts.MixedInstrument.ClockBridge.clause24_complete.trunc_waste 100 3 5
  have hsteps : expectedInputSteps 3 5 = (20 : ℝ≥0∞) := by
    have h' := expectedInputSteps_eq 3 5 (by norm_num) (by norm_num)
    rw [h']
    norm_num
  have hshift : pendingInputMass 100 3 5 = pendingMass 96 3 5 := by
    rw [pendingInputMass_eq 96 3 5 (by norm_num) (by norm_num)]
  rw [hsteps] at h
  exact ⟨h, hshift⟩

/-- The expected number of native instructions of the node instance of the
composed sampler: the instance of the **same** Frozen native race with the
weights `(3, 5)`, truncated at the native budget `104`, costs at most its
untruncated expectation `20` instructions plus `104` times the failure
probability of that node. -/
example : nodeTruncSteps 100 3 5 ≤ (↑3 : ℝ) * (↑5 : ℝ) + (↑3 : ℝ) + 2 +
    ((3 + 1 + 100 : ℕ) : ℝ) * (nodeLaw 100 3 5).pending ∧
    (nodeLaw 100 3 5).pending = pendingProb 100 3 5 := by
  have h := nodeTruncSteps_le 100 3 5 (by norm_num) (by norm_num)
  obtain ⟨_, _, h3⟩ := nodeLaw_eq_loaded 100 3 5 (by norm_num) (by norm_num)
  have hnode : (nodeLaw 100 3 5).pending = pendingProb 100 3 5 := h3
  rw [hnode] at h
  refine ⟨?_, ?_⟩
  · rw [hnode]
    exact h
  · exact hnode

/-- The expected budget of the truncated composed sampler on the tree
`(1, (2, 3))`: at the composed budget `36001` the truncated composed sampler
costs at most the untruncated expectation `49/3` instructions plus the node
budget `36008` times the requested failure probability `1/100`. -/
example : treeTruncSteps (treeTruncationBudget threeBucketTree (1 / 100 : ℝ)) threeBucketTree ≤
    (49 / 3 : ℝ) + ((6 : ℝ) + 1 + 36001) * (1 / 100 : ℝ) := by
  have h := Qatlib.Concepts.MixedInstrument.ClockBridge.clause24_complete.tree_expected threeBucketTree (1 / 100 : ℝ)
    (by simp [PositiveTree, threeBucketTree]) (by norm_num)
  have hbudget : treeTruncationBudget threeBucketTree (1 / 100 : ℝ) = 36001 := by
    norm_num [treeTruncationBudget, treeTruncationBudgetWith, nodeBudget, truncationBudget,
      treeInternalCount, totalWeight, threeBucketTree]
  have hsteps : treeSteps threeBucketTree = 49 / 3 := by
    simp only [treeSteps, totalWeight, threeBucketTree]
    norm_num
  rw [hbudget, hsteps] at h
  rw [hbudget]
  exact h

/-! ### The fee of the real-weight evaluation itself -/

/-- The reliable evaluation of the real weights `(1/3, 2/3)` at the scale `1000`
is charged: the expansion of the two real weights writes `333 + 666 = 999` unary
cells, and the actual program of the same Frozen native race on the encoded
input costs `222113` native instructions on average, so the whole evaluation
costs `223112` native instructions. -/
example : encEvalSteps 1000 (1 / 3 : ℝ) = 333 ∧ encEvalSteps 1000 (2 / 3 : ℝ) = 666 ∧
    encTotalSteps 1000 (1 / 3 : ℝ) (2 / 3 : ℝ) = 223112 := by
  have hA : encWeight 1000 (1 / 3 : ℝ) = 333 := by
    simp only [encWeight]
    norm_num
  have hB : encWeight 1000 (2 / 3 : ℝ) = 666 := by
    simp only [encWeight]
    norm_num
  have hfee : encTotalSteps 1000 (1 / 3 : ℝ) (2 / 3 : ℝ) = 223112 := by
    rw [encTotalSteps_eq 1000 (1 / 3 : ℝ) (2 / 3 : ℝ) (by rw [hA]; norm_num) (by rw [hB]; norm_num)]
    norm_num [hA, hB]
  refine ⟨by norm_num [encEvalSteps, encWeight], by norm_num [encEvalSteps, encWeight], hfee⟩

/-- The bound of that total fee: the reliable evaluation of a real weight pair
at the scale `N` costs at most `N²/4 + 2N + 2` native instructions, so the
evaluation of `(1/3, 2/3)` at the scale `1000` costs at most `252002`. -/
example : encTotalSteps 1000 (1 / 3 : ℝ) (2 / 3 : ℝ) ≤ 252002 := by
  have hA : encWeight 1000 (1 / 3 : ℝ) = 333 := by
    simp only [encWeight]
    norm_num
  have hB : encWeight 1000 (2 / 3 : ℝ) = 666 := by
    simp only [encWeight]
    norm_num
  have h := Qatlib.Concepts.MixedInstrument.ClockBridge.clause23_complete.encoding_fee 1000 (1 / 3 : ℝ) (2 / 3 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by rw [hA]; norm_num) (by rw [hB]; norm_num)
  calc encTotalSteps 1000 (1 / 3 : ℝ) (2 / 3 : ℝ) ≤
      (1000 : ℝ) ^ 2 / 4 + 2 * (1000 : ℝ) + 2 := h
    _ = 252002 := by norm_num


/-! ## The S6 construction layer: the fair-bit law, the fair-bit mass and the
separation of the Born law from the fair-bit law. -/


/-- **The fair-bit law is uniform**, and the rejected mass is the remainder. -/
example (k m : ℕ) (hm : m ≤ 2 ^ k) :
    (∀ i : Fin m, finiteCoinNext k m () (Sum.inl i) = fairBitMass k) ∧
    finiteCoinNext k m () (Sum.inr ()) = fairBitRejectedMass k m :=
  clause23_fair_bit_uniform k m hm

/-- **The fair-bit program of the joint layer is the coin execution** and is
charged the fair-bit cost. -/
example {D E : ℕ} (k m : ℕ) {X : Type} [Fintype X] (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument X D E) :
    (Qatlib.Concepts.AdaptiveCP.BranchTrace.fairBitProgram k m I).next () = finiteCoinNext k m () ∧
    (Qatlib.Concepts.AdaptiveCP.BranchTrace.fairBitProgram k m I).cost () = k :=
  clause23_fair_bit_program k m I

#print axioms Qatlib.Concepts.MixedInstrument.ClockBridge.clause23_fair_bit_uniform
#print axioms Qatlib.Concepts.MixedInstrument.ClockBridge.clause24_born_not_fair_bit
end Tests.RandomBitsRemainderCompletionRegression
