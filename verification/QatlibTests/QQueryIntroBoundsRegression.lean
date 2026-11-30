/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QQueryIntro25.MainResults.DualOrCircuit
import Qatlib.Papers.QQueryIntro25.MainResults.HybridBlockSensitivity
import Qatlib.Papers.QQueryIntro25.MainResults.OracleAction

/-!
# Concrete consumers of query-weight and dual OR bounds

The hybrid bounds are exercised with a one-query bit reader and genuinely
different outputs. The dual witness test uses four bits with two marked
positions and checks the overlap with the all-zero input.
-/

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace QatlibTests.QQueryIntroBoundsRegression

open Qatlib.Papers.QQueryIntro25.MainResults
open Qatlib.Papers.QQueryIntro25.MainResults
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped BigOperators

private abbrev Register := (Fin 1 × Bool) × Unit

private def readBit : Circuit Register := [Step.query]
private def start : Register := ((0, false), ())
private def accept : Finset Register := {((0, true), ())}
private def bit (x : Fin 1 → Bool) : Bool := x 0

/-- A single query writes the bit to the answer register with probability one. -/
private theorem readBit_success (x : Fin 1 → Bool) :
    (2 / 3 : ℝ) ≤ MeasureProb (Run (workspaceBitOracle x) readBit (Ket start))
      (if bit x then accept else acceptᶜ) := by
  have h := lemma21_oracle_action x (0 : Fin 1) false ()
  change Run (workspaceBitOracle x) readBit (Ket start) =
    (if x 0 then Ket (((0 : Fin 1), true), ()) else Ket start) at h
  rw [h]
  cases hb : x 0 <;> simp only [hb, Bool.false_eq_true, ite_false, ite_true, bit]
  · have hp := measureProb_smul_ket (c := (1 : ℂ)) (by simp) start acceptᶜ
    rw [one_smul] at hp
    rw [hp, ite_eq_left (by simp [start, accept])]
    norm_num
  · have hp := measureProb_smul_ket (c := (1 : ℂ)) (by simp)
      ((((0 : Fin 1), true), ()) : Register) accept
    rw [one_smul] at hp
    rw [hp, ite_eq_left (by simp [accept])]
    norm_num

/-- The one-query word has no additional matrix gates. -/
private theorem readBit_unitary : IsUnitaryCircuit readBit := by simp [readBit]

/-- The two possible inputs give distinct output kets and force positive query mass. -/
example : (1 / 36 : ℝ) ≤
    ((oracleQueryInputs (fun _ => true) readBit (Ket start)).map
      (fun φ => MeasureProb φ (disagreeFiber (fun _ => true) (fun _ => false)))).sum := by
  let x : Fin 1 → Bool := fun _ => true
  let y : Fin 1 → Bool := fun _ => false
  have hx := readBit_success x
  have hy := readBit_success y
  have h := theorem10_final_condition x y readBit (Ket start) accept readBit_unitary
    (normalized_ket start) hx hy
  simpa [readBit, QueryCount] using query_count_mul_sum_disagreement_mass x y readBit
    (Ket start) readBit_unitary (normalized_ket start) h

/-- The single address is a sensitive block of the bit reader's target function. -/
example : ({({0} : Finset (Fin 1))} : Finset (Finset (Fin 1))).card
    ≤ 36 * QueryCount readBit ^ 2 := by
  refine sensitive_blocks_card_le_query_count_sq bit readBit (Ket start) accept
    readBit_unitary (normalized_ket start) readBit_success (fun _ => false) _ ?_ ?_
  · intro B hB
    obtain rfl := Finset.mem_singleton.mp hB
    simp [BlockSensitive, flipBlock, bit]
  · intro A hA B hB hne
    exact (hne ((Finset.mem_singleton.mp hA).trans (Finset.mem_singleton.mp hB).symm)).elim

/-- The global bound also applies to the exact one-query bit reader. -/
example : Real.sqrt (blockSensitivity bit : ℝ) / 6 ≤ 1 := by
  simpa [readBit, QueryCount] using sqrt_block_sensitivity_div_six_le_query_count
    bit readBit (Ket start) accept readBit_unitary (normalized_ket start) readBit_success

private def twoMarks (i : Fin 4) : Bool := decide (i = 1 ∨ i = 3)

/-- The all-zero four-bit input is rejected by OR. -/
private theorem or_zero : ORn 4 (allZero 4) = false := by
  simp [ORn, allZero]

/-- The four-bit input with marks at one and three satisfies OR. -/
private theorem or_twoMarks : ORn 4 twoMarks = true := by
  simp [ORn, show ∃ i, twoMarks i = true from ⟨1, by decide⟩]

/-- The witness stores its weight on the first mark, even when a later mark exists. -/
example : orDualWitness 4 twoMarks 3 0 = 0 := by
  have h : Qatlib.Concepts.QueryComplexity.DegreeMethod.OrAndSearchUpper.firstMarked
      4 twoMarks = some 1 := by decide
  simp [orDualWitness, h]

/-- The overlap constraint holds for a concrete positive input with two marks. -/
example : (∑ i : Fin 4, if allZero 4 i ≠ twoMarks i then
    Inner (orDualWitness 4 (allZero 4) i) (orDualWitness 4 twoMarks i) else 0) = 1 :=
  (or_dual_witness_feasible 4 (by decide)).2 (allZero 4) twoMarks or_zero or_twoMarks

/-- A four-bit OR circuit simultaneously succeeds on the zero and two-mark inputs. -/
example : ∃ (r : ℕ) (hr : 0 < r) (C : Circuit ((Fin 4 × Bool) × Fin r))
    (E : Finset ((Fin 4 × Bool) × Fin r)),
    IsUnitaryCircuit C ∧
    (2 / 3 : ℝ) ≤ MeasureProb
      (Run (workspaceBitOracle (allZero 4)) C (Ket ((0, false), ⟨0, hr⟩))) Eᶜ ∧
    (2 / 3 : ℝ) ≤ MeasureProb
      (Run (workspaceBitOracle twoMarks) C (Ket ((0, false), ⟨0, hr⟩))) E := by
  obtain ⟨K, _, h⟩ := exists_uniform_or_query_upper_bound
  obtain ⟨r, hr, C, E, hC, _, hs⟩ := h 4 (by decide)
  refine ⟨r, hr, C, E, hC, ?_, ?_⟩
  · simpa [or_zero] using hs (allZero 4)
  · simpa [or_twoMarks] using hs twoMarks

#print axioms query_count_mul_sum_disagreement_mass
#print axioms sensitive_blocks_card_le_query_count_sq
#print axioms sqrt_block_sensitivity_div_six_le_query_count
#print axioms or_dual_witness_feasible
#print axioms exists_uniform_or_query_upper_bound

end QatlibTests.QQueryIntroBoundsRegression
