/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Insertion.Readout
public import Qatlib.Papers.OrderedInsert99.MainResults.IteratedInsertion
public import Qatlib.Papers.OrderedInsert99.MainResults.Certificate.Small
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact insertion in the original sign and acceptance convention
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Insertion

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.OrderedOracle
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Finset

variable {n k j : ℕ}


variable [NeZero n]

theorem sign_matrix (t : Fin n) :
    insertOracle n t = comparisonPhase (NeZero.pos n) (fun i => decide (i < t)) := by
  rw [same_oracle]
  unfold insertOracle oracleMatrix PhaseOracle
  congr 1
  funext i
  simp only [Fsign, fSign, signs, decide_eq_true_eq]
  split_ifs <;> first | (exfalso; omega) | norm_num

theorem outcomes (t : Fin n) : insertAccept n t = gapOutcomes (NeZero.pos n) t := by
  ext i
  simp only [insertAccept, targetSet, mem_insert, mem_singleton, gapOutcomes,
    mem_filter, mem_univ, true_and, halfLabel, Fin.ext_iff]
  by_cases h : i.val < n
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- A feasible Laurent program supplies the circuit in the sign convention of
the original insertion problem, without any hypothesis on a base search. -/
theorem original (h : exactTIProgram n k) : ExactQueryInsertion n k := by
  obtain ⟨A, hq, _, hs⟩ := actual h
  refine ⟨A.circuit, A.start, A.unitary, A.normalized, hq.le, fun t => ?_⟩
  rw [sign_matrix, outcomes]
  exact hs t

theorem exact_six : ExactQueryInsertion 6 2 := original Certificate.small_6

theorem exact_fifty_two : ExactQueryInsertion 52 3 := original Certificate.three_queries

end Qatlib.Papers.OrderedInsert99.MainResults.Insertion
