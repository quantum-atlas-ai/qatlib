/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Execution.Programs.QPrograms.AdjointProgram

@[expose] public section

/-!
# Read out a power of the amplitude amplification iterate

The input oracle A prepares the initial state. The two fixed reflections R and S
include the chosen global phase convention. A shot executes (A R A† S)^k A,
with no controlled powers or phase register. A classical controller may select
the power and number of shots from earlier outcomes.
-/

noncomputable section

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ProgramKit Qatlib.Concepts.CoherentSim.CoherentOAA

namespace Qatlib.Concepts.AmplitudeCore.CountedPower

variable {I O : Type*} [Fintype I] [DecidableEq I]

/-- Write a preparation followed by k amplification steps in matrix product order. -/
def word (R S : Matrix I I ℂ) : ℕ → List (AdjointStep I)
  | 0 => [.forward]
  | k + 1 => .forward :: .gate R :: .backward :: .gate S :: word R S k

/-- The preparation oracle is supplied only when the shot is executed. -/
def shot {R S : Matrix I I ℂ} (hR : R ∈ Matrix.unitaryGroup I ℂ)
    (hS : S ∈ Matrix.unitaryGroup I ℂ) (decode : I → O) (k : ℕ) : AdjointProgram I O where
  word := word R S k
  unitary := by
    intro V hV
    induction k with
    | zero => simp [word] at hV
    | succ k ih =>
      simp only [word, List.mem_cons, reduceCtorEq, false_or, AdjointStep.gate.injEq] at hV
      rcases hV with rfl | rfl | hV
      · exact hR
      · exact hS
      · exact ih hV
  decode := decode

variable {R S : Matrix I I ℂ} (hR : R ∈ Matrix.unitaryGroup I ℂ)
  (hS : S ∈ Matrix.unitaryGroup I ℂ) (decode : I → O)

/-- Count the initial preparation, both directions of access, and the two fixed
gates for each iterate. At power zero one preparation is still charged. -/
theorem counts (k : ℕ) :
    (shot hR hS decode k).queries = 2 * k + 1 ∧
      (shot hR hS decode k).gates = 2 * k := by
  simp only [shot, AdjointProgram.queries, AdjointProgram.gates]
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    simp only [word, adjointQueryCount, adjointGateCount, ih.1, ih.2]
    omega

omit [Fintype I] [DecidableEq I] in
/-- Count all amplification iterations in a chronological list of (power, shots) pairs. -/
def iterations (batches : List (ℕ × ℕ)) : ℕ :=
  (batches.map fun b => b.2 * b.1).sum

/-- A complete path includes a fresh preparation on each shot, in addition to two
accesses per iteration. The batch sizes and powers need not be uniform. -/
theorem path_queries (batches : List (ℕ × ℕ)) :
    (batches.map fun b => b.2 * (shot hR hS decode b.1).queries).sum =
      2 * iterations batches + (batches.map Prod.snd).sum := by
  induction batches with
  | nil => simp [iterations]
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, (counts hR hS decode b.1).1, ih]
    simp only [iterations, List.map_cons, List.sum_cons]
    ring

/-- All complex amplitudes, including the phase, agree with the ordered product. -/
theorem evaluate_word (A R S : Matrix I I ℂ) (k : ℕ) :
    evaluate A (word R S k) = (A * R * Aᴴ * S) ^ k * A := by
  induction k with
  | zero => simp [word, evaluate, instructionMatrix]
  | succ k ih =>
    simp only [word, evaluate, instructionMatrix, ih, pow_succ', Matrix.mul_assoc]

/-- Run the actual bound word from the chosen input basis state. -/
theorem run_shot {A : Matrix I I ℂ} (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (k : ℕ) (z : I) :
    ((shot hR hS decode k).bind A hA).run 1 (Ket z) =
      ApplyGate ((A * R * Aᴴ * S) ^ k) (ApplyGate A (Ket z)) := by
  rw [AdjointProgram.run_bind]
  simp only [shot, evaluate_word, ApplyGate, Matrix.mulVec_mulVec]

/-- The decoded event probability is the Born mass of its full preimage. -/
theorem prob_shot [DecidableEq O] {A : Matrix I I ℂ} (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (k : ℕ) (z : I) (o : O) :
    ((shot hR hS decode k).bind A hA).prob 1 (Ket z) o =
      MeasureProb (ApplyGate ((A * R * Aᴴ * S) ^ k) (ApplyGate A (Ket z)))
        (Finset.univ.filter fun i => decode i = o) := by
  rw [Program.prob, run_shot]
  rfl

end Qatlib.Concepts.AmplitudeCore.CountedPower
