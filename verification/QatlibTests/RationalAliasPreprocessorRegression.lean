/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Papers.LowRankMatrix19.SQFramework.SqClosureEstimationDefs
public import Qatlib.Papers.LowRankMatrix19.SQFramework.RationalAliasPreprocessorSQ
public meta import Qatlib.Concepts.SqEstimation.AliasPreprocess

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BosonFock.PermAnalysis Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Concepts.ProbabilityCore.DistributionAA Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.SchattenDiamond.DiamondNorm Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Concepts.SqEstimation.AliasPreprocess
open Qatlib.Papers.LowRankMatrix19.SQFramework

/-! Strict consumers of this file: actually run the small/large queue alias table construction `aliasTable`, check
the dequeue step count, the bucket table values, the per-item mass ledger, and that the table distribution equals the
original weights, and consume the abstract dequeue/space budgets and amortization algebra of `rational_alias_preprocessing_correctness_and_resources`; the actual
RAM regression is listed separately. Instance 1 (`![2,1,1]`) verifies the real run result step by step;
instance 2 (`![1,2,3,4]`) includes large→small re-queuing and multiple yields; instance 3 covers zero-weight items. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QatlibTests.RationalAliasPreprocessorRegression


/-! ## Instance 1: u = ![2,1,1] (n = 3, capacity 4)

The real run: small = [1,2], large = [0]; after two exchange steps
`qN = (4,3,3)`, `al = (0,0,0)` (bucket 0 is the self-aliasing default bucket left to the remaining
large entry), `steps = 2`. -/

example : Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasTotal (![2, 1, 1] : Fin 3 → ℕ) = 4 := by decide

example : (aliasTable (![2, 1, 1] : Fin 3 → ℕ)).steps = 2 := by decide

example : (aliasTable (![2, 1, 1] : Fin 3 → ℕ)).small = [] := by decide

example : ∀ i : Fin 3, (aliasTable (![2, 1, 1] : Fin 3 → ℕ)).qN i
    = (![4, 3, 3] : Fin 3 → ℕ) i := by decide

example : ∀ i : Fin 3, (aliasTable (![2, 1, 1] : Fin 3 → ℕ)).al i = 0 := by decide

/-- Conservation of the pending-item count: 3 = 1 remaining in the queues + 2 exchange steps. -/
example : pendCount (aliasTable (![2, 1, 1] : Fin 3 → ℕ))
    + (aliasTable (![2, 1, 1] : Fin 3 → ℕ)).steps = 3 :=
  (rational_alias_preprocessing_correctness_and_resources (![2, 1, 1] : Fin 3 → ℕ) (by decide)).pend_eq

/-- Total dequeue count = 2 × exchange steps ≤ 2n. -/
example : 2 * (aliasTable (![2, 1, 1] : Fin 3 → ℕ)).steps ≤ 2 * 3 :=
  (rational_alias_preprocessing_correctness_and_resources (![2, 1, 1] : Fin 3 → ℕ) (by decide)).dequeue_le

/-- Numerical check of the per-item mass ledger: bucket 0 receives alias fillings of 1 each from buckets 1 and 2. -/
example : (aliasTable (![2, 1, 1] : Fin 3 → ℕ)).qN 0
    + ((4 - 3) + (4 - 3)) = 3 * 2 :=
  (rational_alias_preprocessing_correctness_and_resources (![2, 1, 1] : Fin 3 → ℕ) (by decide)).accounting 0

example : (aliasTable (![2, 1, 1] : Fin 3 → ℕ)).qN 1 = 3 * 1 :=
  (rational_alias_preprocessing_correctness_and_resources (![2, 1, 1] : Fin 3 → ℕ) (by decide)).accounting 1

/-- The table distribution equals the original weights pointwise (ℚ values). -/
example : aliasDist (aliasTable (![2, 1, 1] : Fin 3 → ℕ))
      (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasTotal (![2, 1, 1] : Fin 3 → ℕ)) 0 = 1 / 2 := by
  rw [(rational_alias_preprocessing_correctness_and_resources (![2, 1, 1] : Fin 3 → ℕ) (by decide)).dist_eq 0]
  show ((2 : ℚ)) / 4 = 1 / 2
  norm_num

example : aliasDist (aliasTable (![2, 1, 1] : Fin 3 → ℕ))
      (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasTotal (![2, 1, 1] : Fin 3 → ℕ)) 1 = 1 / 4 := by
  rw [(rational_alias_preprocessing_correctness_and_resources (![2, 1, 1] : Fin 3 → ℕ) (by decide)).dist_eq 1]
  show ((1 : ℚ)) / 4 = 1 / 4
  norm_num

example : aliasDist (aliasTable (![2, 1, 1] : Fin 3 → ℕ))
      (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasTotal (![2, 1, 1] : Fin 3 → ℕ)) 2 = 1 / 4 := by
  rw [(rational_alias_preprocessing_correctness_and_resources (![2, 1, 1] : Fin 3 → ℕ) (by decide)).dist_eq 2]
  show ((1 : ℚ)) / 4 = 1 / 4
  norm_num

/-- Pointwise agreement with the fixed `aliasLaw` (ℝ bridge). -/
example (k : Fin 3) : ((aliasDist (aliasTable (![2, 1, 1] : Fin 3 → ℕ))
      (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasTotal (![2, 1, 1] : Fin 3 → ℕ)) k : ℚ) : ℝ)
      = (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasLaw (![2, 1, 1] : Fin 3 → ℕ) (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasTotal (![2, 1, 1] : Fin 3 → ℕ))
          (by decide) rfl).prob k :=
  (rational_alias_preprocessing_correctness_and_resources (![2, 1, 1] : Fin 3 → ℕ) (by decide)).dist_aliasLaw k

/-! ## Instance 2: u = ![1,2,3,4] (n = 4, capacity 10)

The real run: small = [0,1], large = [2,3]; the first step j=2 yields and returns to small,
and after three exchange steps `qN = (4,8,6,10)`, `al = (2,3,3,3)`, `steps = 3`. -/

example : (aliasTable (![1, 2, 3, 4] : Fin 4 → ℕ)).steps = 3 := by decide

example : ∀ i : Fin 4, (aliasTable (![1, 2, 3, 4] : Fin 4 → ℕ)).qN i
    = (![4, 8, 6, 10] : Fin 4 → ℕ) i := by decide

example : ∀ i : Fin 4, (aliasTable (![1, 2, 3, 4] : Fin 4 → ℕ)).al i
    = (![2, 3, 3, 3] : Fin 4 → ℕ) i := by decide

/-- The per-item ledger is still conserved along the large→small re-queue path (k=3 receives three alias fillings 6+2+4). -/
example : (aliasTable (![1, 2, 3, 4] : Fin 4 → ℕ)).qN 3
    + ∑ i ∈ Finset.univ.filter
        (fun i => i ≠ 3 ∧ (aliasTable (![1, 2, 3, 4] : Fin 4 → ℕ)).al i = 3),
        (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasTotal (![1, 2, 3, 4] : Fin 4 → ℕ)
          - (aliasTable (![1, 2, 3, 4] : Fin 4 → ℕ)).qN i)
    = 4 * 4 :=
  (rational_alias_preprocessing_correctness_and_resources (![1, 2, 3, 4] : Fin 4 → ℕ) (by decide)).accounting 3

example (k : Fin 4) : aliasDist (aliasTable (![1, 2, 3, 4] : Fin 4 → ℕ))
      (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasTotal (![1, 2, 3, 4] : Fin 4 → ℕ)) k
    = (((![1, 2, 3, 4] : Fin 4 → ℕ) k : ℕ) : ℚ) / 10 :=
  (rational_alias_preprocessing_correctness_and_resources (![1, 2, 3, 4] : Fin 4 → ℕ) (by decide)).dist_eq k

example (k : Fin 4) : ((aliasDist (aliasTable (![1, 2, 3, 4] : Fin 4 → ℕ))
      (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasTotal (![1, 2, 3, 4] : Fin 4 → ℕ)) k : ℚ) : ℝ)
      = (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasLaw (![1, 2, 3, 4] : Fin 4 → ℕ) (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasTotal (![1, 2, 3, 4] : Fin 4 → ℕ))
          (by decide) rfl).prob k :=
  (rational_alias_preprocessing_correctness_and_resources (![1, 2, 3, 4] : Fin 4 → ℕ) (by decide)).dist_aliasLaw k

/-! ## Instance 3: zero-weight item u = ![0,4] (n = 2, capacity 4)

The real run: small = [0] (scaled 0 < 4), large = [1]; one exchange step gives
`qN = (0,4)`, `al = (1,1)`: the zero-weight item has main probability 0 and is never sampled. -/

example : (aliasTable (![0, 4] : Fin 2 → ℕ)).steps = 1 := by decide

example : ∀ i : Fin 2, (aliasTable (![0, 4] : Fin 2 → ℕ)).qN i
    = (![0, 4] : Fin 2 → ℕ) i := by decide

example : ∀ i : Fin 2, (aliasTable (![0, 4] : Fin 2 → ℕ)).al i = 1 := by decide

example : aliasDist (aliasTable (![0, 4] : Fin 2 → ℕ))
      (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasTotal (![0, 4] : Fin 2 → ℕ)) 0 = 0 := by
  rw [(rational_alias_preprocessing_correctness_and_resources (![0, 4] : Fin 2 → ℕ) (by decide)).dist_eq 0]
  show ((0 : ℚ)) / 4 = 0
  norm_num

example : aliasDist (aliasTable (![0, 4] : Fin 2 → ℕ))
      (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasTotal (![0, 4] : Fin 2 → ℕ)) 1 = 1 := by
  rw [(rational_alias_preprocessing_correctness_and_resources (![0, 4] : Fin 2 → ℕ) (by decide)).dist_eq 1]
  show ((4 : ℚ)) / 4 = 1
  norm_num

/-! ## SQ amortized preprocessing consumers (cost and amortization) -/

/-- Preprocessing RAM bound: n classification passes + 2 dequeues per exchange step ≤ 3n. -/
example : 4 + 2 * (aliasTable (![1, 2, 3, 4] : Fin 4 → ℕ)).steps
    ≤ aliasPreprocessRam 4 :=
  (rational_alias_preprocessing_correctness_and_resources (![1, 2, 3, 4] : Fin 4 → ℕ) (by decide)).ram_le

/-- Total cost of q samples: preprocessing + q bucket-table reads ≤ 3n + q. -/
example : 4 + 2 * (aliasTable (![1, 2, 3, 4] : Fin 4 → ℕ)).steps + 20 * Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasDrawCost
    ≤ 3 * 4 + 20 :=
  (rational_alias_preprocessing_correctness_and_resources (![1, 2, 3, 4] : Fin 4 → ℕ) (by decide)).total_le 20

/-- Auxiliary space ≤ n: the sum of the two queue lengths is at most n. -/
example : pendCount (aliasTable (![1, 2, 3, 4] : Fin 4 → ℕ)) ≤ 4 :=
  (rational_alias_preprocessing_correctness_and_resources (![1, 2, 3, 4] : Fin 4 → ℕ) (by decide)).auxSpace_le

/-- Bucket table with n items + auxiliary queues with n items + weight scratch with n items ≤ 3 · aliasSpaceCost n. -/
example : 4 + 4 + 4 = 3 * Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasSpaceCost 4 :=
  (rational_alias_preprocessing_correctness_and_resources (![1, 2, 3, 4] : Fin 4 → ℕ) (by decide)).space_eq

/-- Amortization condition (forward): when q ≥ 3n, the preprocessing steps do not dominate the q samples. -/
example : aliasPreprocessRam 4 ≤ 20 * Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasDrawCost :=
  (rational_alias_preprocessing_correctness_and_resources (![1, 2, 3, 4] : Fin 4 → ℕ) (by decide)).amortize_iff 20 |>.mp (by decide)

/-- Amortization condition (converse): when preprocessing dominates, necessarily q < 3n, and it must be accounted for separately. -/
example : ¬ (aliasPreprocessRam 4 ≤ 11 * Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasDrawCost) :=
  fun h => by
    have := (rational_alias_preprocessing_correctness_and_resources (![1, 2, 3, 4] : Fin 4 → ℕ) (by decide)).amortize_iff 11 |>.mp h
    omega


/-! ## Stack-version semantics: the actual run and distribution consistency; RAM cost is not claimed here -/

example : (aliasStackTable (![1, 2, 3, 4] : Fin 4 → ℕ)).steps = 3 := by decide

example : (aliasStackTable (![1, 2, 3, 4] : Fin 4 → ℕ)).small = [] :=
  aliasStackTable_small_empty _

example : AliasInv (![1, 2, 3, 4] : Fin 4 → ℕ) 10
    (aliasStackTable (![1, 2, 3, 4] : Fin 4 → ℕ)) := aliasStackTable_inv _

example (u : Fin 4 → ℕ) (h : 0 < Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasTotal u) (k : Fin 4) :
    aliasDist (aliasStackTable u) (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasTotal u) k = (u k : ℚ) / Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasTotal u :=
  aliasStackTable_dist u h k

example : aliasDist (aliasStackTable (![0, 4] : Fin 2 → ℕ)) 4 0 = 0 := by
  have h := aliasStackTable_dist (![0, 4] : Fin 2 → ℕ) (by decide) 0
  norm_num [Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasTotal, aliasWeightTotal, Fin.sum_univ_two] at h ⊢
  exact h


/-! ## Actual-execution consumers of the three-table RAM

The initial cache is deliberately filled with 999; preprocessing must read the real input and
rewrite all three tables. The `#guard` commands execute the computable RAM interpreter rather than
generating proofs with `native_decide`; its general correctness is handled by the formal refinement
theorems above.
-/

private def scratchRAM (n : ℕ) : AliasRAM n := ramRepresentation
  { small := [], large := [], v := fun _ => 999, qN := fun _ => 999,
    al := fun i => i, steps := 999 }

private def ramInput4 : WordArray 4 ℕ := wordArray ![1, 2, 3, 4]
private def ramTable4 : AliasRAM 4 := ramPreprocess ramInput4 (scratchRAM 4)

#guard ramTable4.qN.val.toList == [4, 8, 6, 10]
#guard ramTable4.al.val.toList.map Fin.val == [2, 3, 3, 3]
#guard ramTable4.exchanges == 3
#guard ramTable4.small.isEmpty

private def ramCount4 (k : Fin 4) : ℕ :=
  (Finset.univ.filter (fun p : Fin 4 × Fin 10 =>
    (ramRun 10 (ramDrawCode p.1 p.2) ramTable4).i = some k)).card

#guard ramCount4 0 == 4
#guard ramCount4 1 == 8
#guard ramCount4 2 == 12
#guard ramCount4 3 == 16

private def ramPairs4 : List (Fin 4 × Fin 10) := [(0, 3), (0, 5), (2, 8)]
#guard (ramSamplesAcc ramPairs4 ramTable4 []).1 == [some 3, some 2, some 0]
#guard (ramSamplesAcc ramPairs4 ramTable4 []).2.qN.val.toList == [4, 8, 6, 10]

#guard (initFullCode 4).length +
  (ramLoopCode (ramInitialize ramInput4 (scratchRAM 4)).total 4
    (ramInitialize ramInput4 (scratchRAM 4)).m).length == 95
#guard (ramSamplesTrace ramPairs4 ramTable4).length == 25

private def ramInputZero : WordArray 2 ℕ := wordArray ![0, 4]
private def ramTableZero : AliasRAM 2 := ramPreprocess ramInputZero (scratchRAM 2)
#guard (Finset.univ.filter (fun p : Fin 2 × Fin 4 =>
  (ramRun 4 (ramDrawCode p.1 p.2) ramTableZero).i = some 0)).card == 0
#guard (Finset.univ.filter (fun p : Fin 2 × Fin 4 =>
  (ramRun 4 (ramDrawCode p.1 p.2) ramTableZero).i = some 1)).card == 8

/-- The actual output law coincides with the SQ canonical-form distribution, rather than merely checking the import. -/
example (k : Fin 4) :
    (ramDrawLaw (U := 10) ramTable4 (positive_input_size ramInput4 (by decide)) (by decide)).prob (some k) =
      (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasLaw (wordRead ramInput4) (aliasWeightTotal (wordRead ramInput4)) (by decide) rfl).prob k :=
  ramPreprocess_sqLaw ramInput4 (scratchRAM 4) (by decide) k

/-- The distribution of the same run is consumed together with all prefix resource bounds. -/
example : (initFullCode 4).length +
    (ramLoopCode (ramInitialize ramInput4 (scratchRAM 4)).total 4
      (ramInitialize ramInput4 (scratchRAM 4)).m).length +
    (ramSamplesTrace ramPairs4 ramTable4).length ≤ 133 := by
  have h := ramPreprocess_and_samples_bound ramInput4 (scratchRAM 4) ramPairs4
  norm_num [ramPairs4] at h
  exact h

example (k : ℕ) : ramWorkspaceWords
    (initRun ramInput4 ((initFullCode 4).take k) ⟨scratchRAM 4, 0, 0, 0, false⟩).m
    ((initFullCode 4).length +
      (ramLoopCode (ramInitialize ramInput4 (scratchRAM 4)).total 4
        (ramInitialize ramInput4 (scratchRAM 4)).m).length) ≤ 576 :=
  ramInitialize_prefix_space ramInput4 (scratchRAM 4) rfl rfl k

example (k : ℕ) : ramWorkspaceWords
    (ramRun (ramInitialize ramInput4 (scratchRAM 4)).total
      ((ramLoopCode (ramInitialize ramInput4 (scratchRAM 4)).total 4
        (ramInitialize ramInput4 (scratchRAM 4)).m).take k)
      (ramInitialize ramInput4 (scratchRAM 4)).m)
    ((initFullCode 4).length +
      (ramLoopCode (ramInitialize ramInput4 (scratchRAM 4)).total 4
        (ramInitialize ramInput4 (scratchRAM 4)).m).length) ≤ 576 :=
  ramLoop_prefix_space ramInput4 (scratchRAM 4) rfl rfl k

end QatlibTests.RationalAliasPreprocessorRegression
