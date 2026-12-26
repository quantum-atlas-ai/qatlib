/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Execution.Programs.QPrograms.AdjointProgram
public import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.ResetDiscard.UnitaryBlockDiscardBound

@[expose] public section

/-!
# Counted oblivious amplification with reset and discard

A segment uses the supplied encoding twice forwards and once backwards. The sign
is absorbed into one of the two fixed reflections. The density matrix is obtained
by discarding the entire ancilla, with no success postselection. The list order is
chronological. A shorter last segment can have a different ancilla dimension and scale.
-/

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath.AncillaSwapBridge
open Qatlib.Concepts.ProgramKit Qatlib.Concepts.CircuitLang.QueryWords
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CoherentSim.ResetDiscard.UnitaryBlockDiscardBound
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Qatlib.Concepts.CoherentSim.ResetDiscard

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- The matrix product W (-R) W† R W with the system as the visible register. -/
def amplification (I : Type*) [Fintype I] [DecidableEq I] (z : A) :
    AdjointProgram (I × A) I where
  word :=
    let J := rightFiberInit (I := I) z
    let R := 1 - (2 : ℂ) • (J * Jᴴ)
    .forward :: .gate (-R) :: .backward :: .gate R :: .forward :: []
  unitary := by
    have hR := reflection_mem_unitaryGroup (rightFiberInit_isIsometry (I := I) z)
    intro V hV
    simp only [List.mem_cons, List.not_mem_nil, AdjointStep.gate.injEq,
      reduceCtorEq, or_false, false_or] at hV
    rcases hV with rfl | rfl
    · rw [Matrix.mem_unitaryGroup_iff', star_neg, neg_mul_neg]
      exact Matrix.mem_unitaryGroup_iff'.mp hR
    · exact hR
  decode := Prod.fst

/-- The encoding, its clean ancilla, and the comparison evolution for a segment.
The comparison target is used only in the error analysis. -/
structure CountedSegment (I : Type*) [Fintype I] [DecidableEq I] where
  dim : ℕ
  zero : Fin dim
  encoding : Matrix (I × Fin dim) (I × Fin dim) ℂ
  unitary : encoding ∈ Matrix.unitaryGroup (I × Fin dim) ℂ
  target : Matrix I I ℂ
  target_unitary : target ∈ Matrix.unitaryGroup I ℂ


namespace CountedSegment

variable (s : CountedSegment I)

/-- The open word used for resource accounting. -/
def program := amplification I s.zero

/-- Bind the encoding to exactly the slots of the counted word. -/
def matrix := Denote 1 (s.program.bind s.encoding s.unitary).word

/-- Full output state transformation, retaining neither the ancilla nor an outcome flag. -/
def channel := rightDiscardChannel s.matrix s.zero

/-- The executed product is the oblivious amplification operator, with its exact sign. -/
theorem matrix_eq :
    s.matrix = oaaWord (rightFiberInit (I := I) s.zero) s.encoding := by
  rw [matrix, AdjointProgram.denote_bind]
  simp only [program, amplification, evaluate, instructionMatrix, oaaWord, Matrix.mul_assoc,
    Matrix.mul_one, neg_mul, mul_neg]

/-- The unamplified encoding block selected by the clean ancilla. -/
def block := rightKraus s.encoding s.zero s.zero

/-- Compute the successful block from the actual bound word. -/
theorem success_block :
    rightKraus s.matrix s.zero s.zero =
      (3 : ℂ) • s.block - (4 : ℂ) • (s.block * s.blockᴴ * s.block) := by
  rw [matrix_eq, rightKraus_self_eq_compress, block, rightKraus_self_eq_compress]
  exact compress_oaaWord_eq_cubic (rightFiberInit_isIsometry s.zero) s.unitary

/-- The operator error of the computed cubic block before discarding. -/
def error : ℝ :=
  ‖(3 : ℂ) • s.block - (4 : ℂ) • (s.block * s.blockᴴ * s.block) - s.target‖

/-- Attach the discard estimate to the actual implementation. -/
def step : SegmentStep I :=
  rightDiscardSegmentStep s.matrix s.zero s.target s.error
    (denote_unitary _ (Submonoid.one_mem _) (s.program.bind s.encoding s.unitary).unitary)
    s.target_unitary (by rw [success_block]; exact le_rfl)

/-- Every segment uses three encoding calls and two fixed matrix gates.
The bound execution has precisely these five instructions. -/
theorem counts :
    s.program.queries = 3 ∧ s.program.gates = 2 ∧
    (s.program.bind s.encoding s.unitary).size = 5 :=
  ⟨rfl, rfl, s.program.size_bind _ _⟩

/-- A single schedule determines both the discarded output and the encoding bill.
The empty schedule has zero cost. Each new segment starts with a fresh ancilla. -/
theorem schedule (ss : List (CountedSegment I)) {ρ : Matrix I I ℂ}
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    let V := composeUnitaryList (ss.map target)
    Matrix.traceNorm (applyChannelList (ss.map channel) ρ - V * ρ * Vᴴ) ≤
        4 * (ss.map error).sum ∧
      (ss.map fun u => u.program.queries).sum = 3 * ss.length ∧
      (ss.map fun u => u.program.gates).sum = 2 * ss.length := by
  have herr := traceNorm_heterogeneous_stepList_le (ss.map step) hρ htr
  simp only [List.map_map] at herr
  have factor : (ss.map fun u => 4 * u.error).sum = 4 * (ss.map error).sum := by
    clear herr
    induction ss with
    | nil => simp
    | cons u us ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
  refine ⟨herr.trans (le_of_eq factor), ?_⟩
  suffices ∀ xs : List (CountedSegment I),
      (xs.map fun u => u.program.queries).sum = 3 * xs.length ∧
      (xs.map fun u => u.program.gates).sum = 2 * xs.length from this ss
  intro xs
  induction xs with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, u.counts.1, u.counts.2.1,
      ih.1, ih.2]
    omega

end CountedSegment

end Qatlib.Concepts.CoherentSim.ResetDiscard
