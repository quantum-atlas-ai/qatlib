/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroundDBrak24.MainResults.RbsCompilation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# CZ accounting for shifted warm-start evaluations

[GroundDBrak24], Fig. 3, Table 1, and Appendix IX, count physical controlled-Z
instructions in circuit evaluations. We use the ordered RBS supports from the
authors' periodic warm-start implementation. The shift schedule distinguishes
the two rotation occurrences sharing a parameter and the two signs for each
occurrence. The reported circuit size per qubit is total CZ instructions divided
by the number of wires. Optimizer evaluation counts and any device-dependent
compilation or routing costs are independent inputs to the resource ledger.
-/

namespace Qatlib.Papers.GroundDBrak24.MainResults.CzAccounting

open scoped BigOperators
open RbsCompilation (Stage stages)

/-- The ordered wire pair passed to an RBS call. -/
abbrev WirePair := ℕ × ℕ

/-- The source loop with bounds `start, width`, stride `jump + 1`, and cyclic target. -/
def connectPairs (width jump start : ℕ) : List WirePair :=
  (List.range' start ((width - start + jump) / (jump + 1)) (jump + 1)).map
    fun q => (q, (q + jump) % width)

/-- One periodic layer as emitted by the five calls in the authors' warm-start ansatz. -/
def periodicLayer (width : ℕ) : List WirePair :=
  connectPairs width 1 0 ++ connectPairs width 1 1 ++
    connectPairs width 2 0 ++ connectPairs width 2 1 ++ connectPairs width 2 3

/-- Repeat the RBS layer in execution order, giving each occurrence its own parameter. -/
def warmRbsWord (width : ℕ) : ℕ → List WirePair
  | 0 => []
  | layers + 1 => periodicLayer width ++ warmRbsWord width layers

/-- Each layer contributes its full list of independently parametrized calls. -/
theorem warm_rbs_length (width layers : ℕ) :
    (warmRbsWord width layers).length = (periodicLayer width).length * layers := by
  induction layers with
  | zero => simp [warmRbsWord]
  | succ layers ih => simp [warmRbsWord, ih, Nat.mul_succ, Nat.add_comm]

/-- The ten-wire layout keeps every pair in the author implementation's execution order. -/
theorem ten_wire_layer_layout :
    periodicLayer 10 =
      [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9),
       (1, 2), (3, 4), (5, 6), (7, 8), (9, 0),
       (0, 2), (3, 5), (6, 8), (9, 1), (1, 3), (4, 6), (7, 9),
       (3, 5), (6, 8), (9, 1)] := by
  decide

/-- The ten-wire periodic layer contains twenty RBS calls, including repeated supports. -/
theorem ten_wire_layer_length : (periodicLayer 10).length = 20 := by
  decide

/-- A physical circuit instruction with its actual wires and rotation angle. -/
inductive NativeGate where
  | x (wire : ℕ)
  | h (wire : ℕ)
  | ry (wire : ℕ) (angle : ℝ)
  | cz (wires : WirePair)

/-- CZ is the two-qubit gate counted in the numerical ledger. -/
def isCz : NativeGate → Bool
  | .cz _ => true
  | _ => false

/-- Count the actual CZ entries of a circuit word. -/
def czCount (word : List NativeGate) : ℕ := (word.filter isCz).length

/-- Counting CZ instructions is additive under execution of consecutive fragments. -/
theorem cz_count_append (first second : List NativeGate) :
    czCount (first ++ second) = czCount first + czCount second := by
  simp [czCount]

/-- Expand the shared beam-splitter word into single-wire gates and CZ instructions.
The two pulse angles may be shifted independently when estimating a derivative. -/
def expandRbs (pair : WirePair) (left right : ℝ) : List NativeGate :=
  stages.flatMap fun stage =>
    match stage with
    | .hadamardPair => [.h pair.1, .h pair.2]
    | .controlledZ => [.cz pair]
    | .oppositeRotations => [.ry pair.1 left, .ry pair.2 right]

/-- The CZ count is two for an RBS word at any values of its two rotation angles. -/
theorem expand_rbs_cz_count (pair : WirePair) (left right : ℝ) :
    czCount (expandRbs pair left right) = 2 := by
  rfl

/-- Emit native instructions for the listed RBS calls using independent pulse angles. -/
def compileRbs : List WirePair → (ℕ → Fin 2 → ℝ) → List NativeGate
  | [], _ => []
  | pair :: rest, angles =>
    expandRbs pair (angles 0 0) (angles 0 1) ++ compileRbs rest (fun j => angles (j + 1))

/-- Every physical RBS word contributes precisely two CZs per actual RBS call. -/
theorem compile_rbs_cz_count (word : List WirePair) (angles : ℕ → Fin 2 → ℝ) :
    czCount (compileRbs word angles) = 2 * word.length := by
  induction word generalizing angles with
  | nil => rfl
  | cons pair rest ih =>
      rw [compileRbs, cz_count_append, expand_rbs_cz_count, ih, List.length_cons, Nat.mul_succ,
        Nat.add_comm]

/-- The half-filled input is prepared with single-qubit X gates before applying the RBS word. -/
def compiledWarm (width : ℕ) (word : List WirePair) (angles : ℕ → Fin 2 → ℝ) :
    List NativeGate :=
  (List.range (width / 2)).map NativeGate.x ++ compileRbs word angles

/-- The input preparation uses only local gates, so it has zero CZ cost. -/
theorem compiled_warm_cz_count (width : ℕ) (word : List WirePair) (angles : ℕ → Fin 2 → ℝ) :
    czCount (compiledWarm width word angles) = 2 * word.length := by
  rw [compiledWarm, cz_count_append, compile_rbs_cz_count]
  have zero : ∀ wires : List ℕ, czCount (wires.map NativeGate.x) = 0 := by
    intro wires
    induction wires with
    | nil => rfl
    | cons wire rest ih => simp [czCount, isCz]
  rw [zero, Nat.zero_add]

/-- A training evaluation records the epoch, parameter, rotated occurrence, and shift sign. -/
abbrev TrainingTrial (epochs parameters : ℕ) :=
  Fin epochs × Fin parameters × Fin 2 × Fin 2

/-- Pulse angles for one parameter-shift circuit. Each trial changes one physical rotation. -/
noncomputable def trialAngles {epochs parameters : ℕ} (angle : ℕ → ℝ) (offset : ℝ)
    (trial : TrainingTrial epochs parameters) (j : ℕ) (lane : Fin 2) : ℝ :=
  (if lane = 0 then angle j / 2 else -(angle j / 2)) +
    if j = trial.2.1.val ∧ lane = trial.2.2.1 then
      if trial.2.2.2 = 0 then offset else -offset
    else 0

/-- Count the CZ instructions in the circuits run for all shifted gradient evaluations. -/
noncomputable def vqeCost (width epochs : ℕ) (word : List WirePair)
    (angle : ℕ → ℝ) (offset : ℝ) : ℕ :=
  ∑ trial : TrainingTrial epochs word.length,
    czCount (compiledWarm width word (trialAngles angle offset trial))

/-- Eq. (43) with four expectation evaluations per RBS parameter and actual CZ word size. -/
theorem vqe_cost_eq (width epochs : ℕ) (word : List WirePair)
    (angle : ℕ → ℝ) (offset : ℝ) :
    vqeCost width epochs word angle offset = 4 * word.length * epochs * (2 * word.length) := by
  calc
    vqeCost width epochs word angle offset =
        Fintype.card (TrainingTrial epochs word.length) * (2 * word.length) :=
      Finset.sum_const_nat fun trial _ => compiled_warm_cz_count width word (trialAngles angle offset trial)
    _ = _ := by
      simp only [TrainingTrial, Fintype.card_prod, Fintype.card_fin]
      ring

/-- Add the actual CZ instructions emitted by the refinement evaluation schedule to training. -/
def refinementCost (training : ℕ) (evaluationCircuits : List (List NativeGate)) : ℕ :=
  training + (evaluationCircuits.map czCount).sum

/-- Eq. (45) when each of the recorded refinement evaluations runs the same gate layout. -/
theorem refinement_cost_eq {training n : ℕ} {circuits : List (List NativeGate)}
    (sameCost : ∀ circuit ∈ circuits, czCount circuit = n) :
    refinementCost training circuits = training + circuits.length * n := by
  suffices (circuits.map czCount).sum = circuits.length * n by simp [refinementCost, this]
  induction circuits with
  | nil => simp
  | cons circuit rest ih =>
      have first := sameCost circuit (List.mem_cons_self)
      have others : ∀ word ∈ rest, czCount word = n := by
        intro word hw
        exact sameCost word (List.mem_cons_of_mem circuit hw)
      simp [first, ih others, Nat.succ_mul, Nat.add_comm]

/-- The reported CZ per qubit in the ten-wire warm-start circuit is four per RBS layer. -/
theorem ten_wire_cz_per_qubit (layers : ℕ) (angles : ℕ → Fin 2 → ℝ) :
    czCount (compiledWarm 10 (warmRbsWord 10 layers) angles) / 10 = 4 * layers := by
  rw [compiled_warm_cz_count, warm_rbs_length, ten_wire_layer_length]
  omega

/-- Table 1's three short-training warm-start costs follow from the actual periodic layout. -/
theorem table_warm_costs (angle : ℕ → ℝ) (offset : ℝ) :
    vqeCost 10 500 (warmRbsWord 10 3) angle offset = 14400000 ∧
    vqeCost 10 500 (warmRbsWord 10 4) angle offset = 25600000 ∧
    vqeCost 10 500 (warmRbsWord 10 5) angle offset = 40000000 := by
  norm_num [vqe_cost_eq, warm_rbs_length, ten_wire_layer_length]

/-- Table 1's longer training costs differ only by the number of Adam iterations. -/
theorem table_long_warm_costs (angle : ℕ → ℝ) (offset : ℝ) :
    vqeCost 10 2000 (warmRbsWord 10 3) angle offset = 57600000 ∧
    vqeCost 10 2000 (warmRbsWord 10 4) angle offset = 102400000 ∧
    vqeCost 10 2000 (warmRbsWord 10 5) angle offset = 160000000 := by
  norm_num [vqe_cost_eq, warm_rbs_length, ten_wire_layer_length]

end Qatlib.Papers.GroundDBrak24.MainResults.CzAccounting
