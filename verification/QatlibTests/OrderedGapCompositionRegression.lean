/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.OrderedOracle.RecursiveSearch.CountedInsertion
import Qatlib.Concepts.OrderedOracle.RecursiveSearch.PhaseReadout
import Qatlib.Papers.OrderedInsert99.MainResults.InvariantDefs
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Recursive gap-search consumer

Exercise the public API on a two-comparison ternary routine, including a padded
search and sorting with repeated keys. Check that the phase convention and
readout of the published ordered-insertion predicate feed the same recursion.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.OrderedGapComposition

open Qatlib.Concepts.OrderedOracle
open Qatlib.Papers.OrderedInsert99.MainResults
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryComplexity.DegreeMethod

/-- Check the upper ternary boundary and, when needed, the lower one.
The base routine charges the worst-case count of two classical comparisons. -/
private def ternary : ExactThresholdRoutine 3 where
  run oracle := if oracle 1 then 2 else if oracle 0 then 1 else 0
  queries := 2
  exactness := by decide

example : findGap ternary (fun i : Fin 4 => decide (i.val < 4)) = (4, 4) := by
  exact find_gap_exact ternary (by decide) _ ⟨4, by decide⟩ (fun _ => rfl)

example : findGap ternary (fun i : Fin 8 => decide (i.val < 7)) = (7, 4) := by
  exact find_gap_power_exact ternary (b := 3) (d := 2) (by decide) (by decide)
    _ (7 : Fin 9) (fun _ => rfl)

example : sortWithSearch ternary ([4, 1, 4, 2, 0] : List ℕ) = ([0, 1, 2, 4, 4], 12) := by
  decide

example : (sortWithSearch ternary ([4, 1, 4, 2, 0] : List ℕ)).2 ≤ 20 := by
  exact (sort_with_search_correct ternary (by decide) (k := 2) (by decide)
    ([4, 1, 4, 2, 0] : List ℕ)).2.2

/-- The four-dimensional Walsh gate decodes both binary threshold phases. -/
private noncomputable def walsh : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1 / 2, 1 / 2, 1 / 2, 1 / 2; 1 / 2, -1 / 2, 1 / 2, -1 / 2;
    1 / 2, 1 / 2, -1 / 2, -1 / 2; 1 / 2, -1 / 2, -1 / 2, 1 / 2]

/-- The Walsh gate has orthonormal rows. -/
private theorem walsh_unitary : walsh ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [walsh, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
      Matrix.one_apply, map_ofNat]

/-- One oracle call followed by the Walsh gate distinguishes the two binary gaps. -/
private noncomputable def binaryCircuit : QueryAlgorithm (Fin 4) where
  circuit := [.query, .gate walsh]
  start := fun _ => 1 / 2
  unitary := by simp [walsh_unitary]
  normalized := by norm_num [Normalized, Fin.sum_univ_succ, norm_div]

/-- The two thresholds put unit Born weight on distinct decoded outcomes. -/
private theorem binary_solves :
    SolvesWithError
      (fun t : Fin 2 => comparisonPhase (by decide) (fun i => decide (i < t)))
      (gapOutcomes (by decide)) binaryCircuit.circuit binaryCircuit.start 0 := by
  intro t
  fin_cases t
  · refine (le_of_eq ?_).trans (Finset.single_le_sum (f := BornProb _)
      (fun i _ => bornProb_nonneg _ i)
      (show (2 : Fin 4) ∈ gapOutcomes (b := 2) (by decide) 0 by decide))
    have hphase :
        comparisonPhase (by decide : 0 < 2) (fun i => decide (i < (0 : Fin 2))) =
          Matrix.diagonal (![1, 1, -1, -1] : Fin 4 → ℂ) := by
      unfold comparisonPhase
      congr 1
      funext i
      fin_cases i <;> norm_num [signedComparison, halfLabel, Fin.lt_def]
    change 1 - 0 = BornProb
      (Run (comparisonPhase (by decide : 0 < 2) (fun i => decide (i < (0 : Fin 2))))
        binaryCircuit.circuit binaryCircuit.start) (2 : Fin 4)
    rw [hphase]
    norm_num [binaryCircuit, BornProb, ApplyGate, Matrix.vecMul_diagonal,
      Matrix.mulVec, dotProduct, walsh, Fin.sum_univ_succ]
  · refine (le_of_eq ?_).trans (Finset.single_le_sum (f := BornProb _)
      (fun i _ => bornProb_nonneg _ i)
      (show (3 : Fin 4) ∈ gapOutcomes (b := 2) (by decide) 1 by decide))
    norm_num [binaryCircuit, BornProb, ApplyGate, comparisonPhase, Matrix.vecMul_diagonal,
      Matrix.mulVec, dotProduct, walsh, Fin.sum_univ_succ, signedComparison, halfLabel,
      Fin.lt_def]

example :
    let base := Qatlib.Concepts.OrderedOracle.QueryAlgorithm.toThresholdRoutine
      (b := 2) (by decide) binaryCircuit binary_solves
    findGap base (fun i : Fin 4 => decide (i.val < 3)) = (3, 3) := by
  dsimp only
  exact find_gap_exact _ (by decide) _ ⟨3, by decide⟩ (fun _ => rfl)

/-- The doubled phase matrices coincide with the published insertion matrices. -/
private theorem insertion_phase_eq {b : ℕ} (hb : 0 < b) (t : Fin b) :
    comparisonPhase hb (fun i => decide (i < t)) = insertOracle b t := by
  unfold comparisonPhase insertOracle oracleMatrix
  congr 1
  funext i
  have hi := i.isLt
  by_cases h : i.val < b
  · simp [signedComparison, Fsign, fSign, halfLabel, h, Nat.mod_eq_of_lt h, Fin.lt_def]
  · have hm : i.val % b = i.val - b := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    by_cases hs : i.val - b < t.val <;>
      simp [signedComparison, Fsign, fSign, halfLabel, h, hm, hs, Fin.lt_def]

/-- The modulo readout picks exactly the two published accepting basis states. -/
private theorem insertion_outcomes_eq {b : ℕ} (hb : 0 < b) (t : Fin b) :
    gapOutcomes hb t = insertAccept b t := by
  ext i
  have hi := i.isLt
  have ht := t.isLt
  simp only [gapOutcomes, Finset.mem_filter, Finset.mem_univ, true_and, insertAccept, targetSet,
    Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, halfLabel]
  by_cases h : i.val < b
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- A verified circuit in the published model supplies one uniform query budget
for every padded insertion instance, including sizes beyond the base. -/
private theorem compose_published_insertion {b k : ℕ} (hb : 1 < b)
    (h : ExactQueryInsertion b k) :
    ∃ base : ExactThresholdRoutine b, base.queries ≤ k ∧
      ∀ (n : ℕ) (t : Fin (n + 1)),
        findGap base (fun i : Fin n => decide (i.val < t.val)) =
          (t.val, base.queries * Nat.clog b (n + 1)) := by
  obtain ⟨C, ψ, hu, hn, hk, hs⟩ := h
  let A : QueryAlgorithm (Idx b) := ⟨C, ψ, hu, hn⟩
  have hb' : 0 < b := by omega
  have hsolve : SolvesWithError
      (fun t : Fin b => comparisonPhase hb' (fun i => decide (i < t)))
      (gapOutcomes hb') A.circuit A.start 0 := by
    intro t
    simpa only [insertion_phase_eq hb', insertion_outcomes_eq hb'] using hs t
  let base := Qatlib.Concepts.OrderedOracle.QueryAlgorithm.toThresholdRoutine hb' A hsolve
  exact ⟨base, hk, fun _ t => find_gap_exact base hb _ t (fun _ => rfl)⟩

#print axioms search_power_exact
#print axioms find_gap_exact
#print axioms find_gap_correct
#print axioms find_gap_power_exact
#print axioms comparison_phase_unitary
#print axioms comparison_phase_readdress
#print axioms QueryAlgorithm.toThresholdRoutine
#print axioms insert_with_search_eq
#print axioms sort_with_search_eq
#print axioms sort_with_search_correct
#print axioms binary_solves
#print axioms compose_published_insertion

end QatlibTests.OrderedGapComposition
